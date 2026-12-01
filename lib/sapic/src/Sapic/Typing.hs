{-# LANGUAGE ViewPatterns #-}

module Sapic.Typing
  ( typeTheory
  , typeTheoryForExport
  , typeTheoryEnv
  , typeTermsWithEnv
  , typeProcess
  , TypingEnvironment (..)
  ) where

import Control.Monad.Catch
import Control.Monad.Fresh
import Control.Monad.Trans.PreciseFresh qualified as Precise
import Control.Monad.Trans.State.Lazy
import Data.Bifunctor (Bifunctor(second))
import Data.Foldable qualified as F
import Data.List qualified as List
import Data.Map.Strict qualified as Map
import Data.Maybe
import Data.Set qualified as S
import Data.Tuple
import Data.Typeable (Typeable)
import GHC.Stack (HasCallStack)

import Theory
import Theory.Sapic
import Term.SubtermRule
import Sapic.Exceptions
import Sapic.Bindings

-- | Smaller-or-equal / More-or-equally-specific relation on types.
smallerType :: Eq a => Maybe a -> Maybe a -> Bool
smallerType _ Nothing = True
smallerType (Just t) (Just t') = t == t'
smallerType Nothing  (Just _) = False

data TypingException = CannotMerge SapicType SapicType
instance Show TypingException
    where
        show (CannotMerge t1 t2) = "Cannot merge types" ++ show t1 ++ " and " ++ show t2 ++ "."
instance Exception TypingException

-- | Largest lower bound on types. Give the more specific of two types, unless
-- they are contradicting. Can also be used as Either type.
sqcap :: MonadThrow m => Maybe String -> Maybe String -> m (Maybe String)
sqcap t1 t2
          | t1 `smallerType` t2 = return t1
          | t2 `smallerType` t1 = return t2
          | otherwise = throwM (CannotMerge t1 t2)

-- | Default type for function with unspecified types or no type
defaultFunctionType :: Int -> ([Maybe a1], Maybe a2)
defaultFunctionType n =  (replicate n Nothing ,Nothing) -- if no type defined, assume Nothing^n -> Nothing

data TypingEnvironment = TypingEnvironment {
        vars :: Map.Map LVar SapicType
    ,   funs :: Map.Map UserDefinedSym ([SapicType],SapicType)
    ,   events :: Map.Map FactTag [SapicType]
} deriving (Show, Eq)

-- | Try to type term `t` with a type more specific than `tt`. Returns typed
-- term and its type in a Throw-Monad that contains the TypingEnvironment state.
typeWith :: (MonadThrow m, MonadCatch m) =>
    Term (Lit Name SapicLVar)
    -> Maybe String
    -> StateT
        TypingEnvironment m (Term (Lit Name SapicLVar), SapicType)
typeWith t tt
    | Lit2 (Var v) <- viewTerm2 t , lvar' <- slvar v -- CASE: variable
    = do
        stype' <-
            if lvarSort lvar' == LSortPub then
                return Nothing
            else do
                maybeType <- Map.lookup lvar' <$> gets (.vars)
                case maybeType of
                    Nothing -> throwM $ WFUnbound (S.singleton lvar')
                    Just t' -> return t'
        t' <- catch (sqcap stype' tt) (sqHandler t)
        te <- get
        modify' (\s -> s { vars = Map.insert (slvar v) t' te.vars })
        return (termViewToTerm $ Lit (Var (SapicLVar lvar' t')), t')
    | FAppNoEq fs@(_,(n,_,_,_)) ts   <- viewTerm2 t -- CASE: standard function application
    = do
        -- First determine output type of function from target constraint and update FunctionTypingEnvironment
        (intypes1,outtype1) <- getFun n (NoEqUser fs)
        mintype1 <- catch (sqcap outtype1 tt) (sqHandler t)
        insertFun (NoEqUser fs) (intypes1, mintype1)
        -- Then try to type arguments
        (_,ptypes) <- unzip <$> zipWithM typeWith ts intypes1
        -- From typing our arguments, we might have learned a more precise
        -- output type, e.g., for t=h(h(x:lol)) we learn that h must have output
        -- lol.
        -- So we recompute the output type ...
        (intypes2,outtype2) <- getFun n (NoEqUser fs)
        mintype2 <- catch (sqcap outtype2 tt) (sqHandler t)
        insertFun (NoEqUser fs) (ptypes, mintype2)
        -- ... and now type the arguments for real.
        (ts',ptypes') <- unzip <$> zipWithM typeWith ts intypes2
        insertFun (NoEqUser fs) (ptypes', outtype2)
        return (termViewToTerm $ FApp (NoEq fs) ts', outtype2)
    | FApp fs ts <- viewTerm t = do  -- list, AC or C symbol: ignore, i.e., assume polymorphic
        ts' <- mapM (\t' -> fst <$> typeWith t' Nothing) ts
        return (termViewToTerm $ FApp fs ts', Nothing)
    | otherwise = return (t, Nothing) -- This case should never occur.
    where
        insertFun fs newFunType = do
                    fte <- gets (.funs)
                    case Map.lookup fs fte of
                        Nothing -> modify' (\s -> s {funs =  Map.insert fs newFunType fte })
                        Just oldFunType -> do
                            case mergeFunTypes newFunType oldFunType of
                                Right mergedFunType ->
                                  modify' (\s -> s {funs =  Map.insert fs mergedFunType fte })
                                Left _ -> throwM $ TypingErrorFunctionMerge fs newFunType oldFunType
        getFun n fs = do
            maybeFType <- Map.lookup fs <$> gets (.funs)
            return $ fromMaybe (defaultFunctionType n) maybeFType
        mergeFunTypes (ins1,out1) (ins2,out2)= do
            ins <- zipWithM sqcap ins1 ins2
            out <- sqcap out1 out2
            return (ins,out)
        sqHandler term (CannotMerge outt tterm) =
                throwM $ TypingError term outt tterm

-- | Types a term with a given environment
-- | Ignores unbounded vars by populating the set of bound vars with all free vars inside terms
typeTermsWithEnv ::  (MonadThrow m, MonadCatch m) => TypingEnvironment -> [Term (Lit Name SapicLVar)] -> m TypingEnvironment
typeTermsWithEnv typeEnv terms = execStateT (mapM typeWith' terms) typeEnv'
         where typeWith' t = typeWith t Nothing
               freeVars = foldl (\acc x -> acc `List.union` frees x) [] (map toLNTerm terms)
               nVars = foldl (\acc x -> Map.insert x Nothing acc ) typeEnv.vars freeVars
               typeEnv' = typeEnv{ vars = nVars}

typeProcess :: (GoodAnnotation a, MonadThrow m, MonadCatch m, Show a, Typeable a) =>
    Process a SapicLVar ->  StateT
        TypingEnvironment m (Process a SapicLVar)
typeProcess p = do
    typed <- traverseProcess fNull fAct fComb gAct gComb p
    finalTypes <- gets (.vars)
    return $ applyInferredTypes finalTypes typed
     where
        -- fNull/fAcc/fComb collect variables that are bound when going downwards
        fNull ann  = return (ProcessNull ann)
        fAct _ ac         = insertDeclarations (actionBinderDeclarations ac)
        fComb _ c         = insertDeclarations (combinatorBinderDeclarations c)
        -- gAct/gComb reconstruct process tree assigning types to the terms
        gAct ac@(Event (Fact tag _ ts)) ann r = do -- r is typed subprocess
            ac' <- traverseTermsAction (typeWith' $ ProcessAction ac ann r) typeWithFact typeWithVar ac
            argTypes <- mapM (`typeWith` Nothing) ts
            te <- get
            _ <- modify' (\s -> s { events = Map.insert tag (map snd argTypes) te.events })
            return (ProcessAction ac' ann r)
        gAct ac ann r = do -- r is typed subprocess
            ac' <- traverseTermsAction (typeWith' $ ProcessAction ac ann r) typeWithFact typeWithVar ac
            return (ProcessAction ac' ann r)
        gComb c ann rl rr = do
            c' <- traverseTermsComb (typeWith' $ ProcessComb c ann rl rr) typeWithFact typeWithVar c
            return $ ProcessComb c' ann rl rr
        typeWith' p' t = catch (fst <$> typeWith t Nothing) (handleEx p')
        typeWithVar  v -- variables are correctly typed, as we just inserted them
            | Nothing <- stype v = return $ SapicLVar (slvar v) defaultSapicType
            | otherwise = return v
        typeWithFact = return -- Formula variables can be quantified; leave their annotations unchanged.
        -- Merge only declarations from this node. Inserting the merged map
        -- afterwards preserves rejection of rebinding across process nodes.
        insertDeclarations declarations = do
            merged <- foldM mergeDeclaration Map.empty declarations
            F.traverse_ insertVar (Map.elems merged)
        mergeDeclaration local v = do
            ty <- case Map.lookup (slvar v) local of
                Nothing -> return (stype v)
                Just previous -> catch (sqcap (stype previous) (stype v))
                    (\(CannotMerge a b) -> throwM $ TypingError (varTerm v) a b)
            return $ Map.insert (slvar v) (SapicLVar (slvar v) ty) local
        insertVar v = do
            te <- get
            case Map.lookup (slvar v) te.vars of
                Just _ -> throwM $ WFBoundTwice v
                Nothing ->
                  modify' (\s -> s { vars = Map.insert (slvar v) (stype v) te.vars })
        handleEx p' wferror = throwM $ ProcessNotWellformed wferror (Just p')

-- | Copy the inferred variable types to terms, binders and locations in the
-- process just typed. If a variable is absent from the typing environment,
-- keep its existing annotation.
-- For example, in @out(f(s)); P@ we type the subprocess @P@ first. If @P@
-- uses @s@ as a location and the argument of @f@ gives @s@ a more specific
-- type, the location needs that type too.
applyInferredTypes :: GoodAnnotation a => Map.Map LVar SapicType -> Process a SapicLVar -> Process a SapicLVar
applyInferredTypes types = go
  where
    typedVar v = SapicLVar (slvar v) $ Map.findWithDefault (stype v) (slvar v) types
    typedTerm = fmap $ fmap typedVar
    typedAnn = mapProcessParsedAnnotation $ \ann ->
        ann { location = fmap typedTerm (location ann) }
    -- Keep the annotations in formulas because their variables can be quantified.
    go (ProcessNull ann) = ProcessNull (typedAnn ann)
    go (ProcessAction ac ann r) =
        ProcessAction (mapTermsAction typedTerm id typedVar ac) (typedAnn ann) (go r)
    go (ProcessComb c ann l r) =
        ProcessComb (mapTermsComb typedTerm id typedVar c) (typedAnn ann) (go l) (go r)

toSapicLVar :: LVar -> SapicLVar
toSapicLVar v = SapicLVar v Nothing

toSapicTerm :: LNTerm -> SapicTerm
toSapicTerm = fmap f
  where
    f (Con c) = Con c
    f (Var v) = Var $ toSapicLVar v

typeRule ::  (MonadThrow m, MonadCatch m) =>  TypingEnvironment -> CtxtStRule -> m TypingEnvironment
typeRule typeEnv r | (lhs `RRule` rhs) <- ctxtStRuleToRRule r = do
                       typeTermsWithEnv typeEnv (map toSapicTerm [lhs, rhs])

initTEFromSig :: (MonadThrow m, MonadCatch m) => OpenTheory -> m TypingEnvironment
initTEFromSig th = do
  foldM typeRule initTE sigRules
  where
    -- we load all funs and add default type
    sig = th._thySignature._sigMaudeInfo
    funSet = stFunSyms sig
    funACSet = stACFunSyms sig
    funTyped = foldMap (\fs@(_,(n,_,_,_)) -> Map.singleton (NoEqUser fs) (defaultFunctionType n)) funSet
    funACTyped = foldMap (\fs@(_,(_,_,_)) -> Map.singleton (ACfctUser fs) (defaultFunctionType 2)) funACSet
    funAll = Map.union funTyped funACTyped
    -- we then also add the custom used defined types
    withUserDefinedFuns = foldr (\(s,inp,out) acc -> Map.insert s (inp,out) acc) funAll (theoryFunctionTypingInfos th)
    initTE = TypingEnvironment{
                vars = Map.empty,
                funs =  withUserDefinedFuns,
                events = Map.empty
                 }
    sigRules = stRules sig


typeTheoryEnv :: (MonadThrow m, MonadCatch m) => OpenTheory -> m (OpenTheory, TypingEnvironment)
-- typeTheory :: Theory sig c r p TranslationElement -> m (Theory sig c r p TranslationElement)
typeTheoryEnv th = do
    initTE <- initTEFromSig th
    (thaux, fteaux) <- runStateT (mapMProcesses typeAndRenameProcess th) initTE
    (th', fte) <- runStateT (mapMProcessesDef typeAndRenameProcessDef thaux) fteaux
    let th'' = Map.foldrWithKey addFunctionTypingInfo' (clearFunctionTypingInfos th') fte.funs
    return (th'', fte)
    where
        typeAndRenameProcess p = do
                pUnique <- renameUnique p
                modify' (\s -> s { vars = Map.empty})
                typeProcess pUnique
        typeAndRenameProcessDef p = do
                let pr = p._pBody
                -- Annotations constrain types, not binding identities.
                let bound = S.fromList $ map toLVar $ accBindings pr
                let pvars = fromMaybe (filter ((`S.notMember` bound) . toLVar) $
                                      S.toList (varsProc pr)) p._pVars
                let aux_pr = ProcessAction (ChIn Nothing (fAppList (map varTerm pvars)) S.empty) mempty pr
                renamedP <- typeAndRenameProcess aux_pr
                case renamedP of
                  ProcessAction (ChIn _ (viewTerm2 -> FList tVars) _) _ prf ->
                    return $ p { _pBody = prf, _pVars = Just $ map termVar' tVars}
                  _ -> return p -- should not be taken
        addFunctionTypingInfo' sym (ins,out) = addFunctionTypingInfo (sym, ins,out)

-- | Type the Sapic processes in a theory
typeTheory :: (MonadThrow m, MonadCatch m) => OpenTheory -> m OpenTheory
typeTheory th = fst <$> typeTheoryEnv th

-- | MSR translation uses the process body with the arguments already
-- substituted by the parser. Export can print a process definition and its
-- calls separately. For @let P(pat_x) = in(pat_x)@, the call @P('a')@ should
-- read only @'a'@. If typing renames the input variable independently of the
-- parameter, the input accepts any message.
-- A definition written as @let P = ...@ can also use a variable from the
-- caller. Typing the definition alone can add a parameter to @P@ even though
-- its calls have no arguments. In both cases we drop the 'ProcessCall' node,
-- keep the typed body beneath it and omit the separate definition from the export.
typeTheoryForExport :: (MonadThrow m, MonadCatch m) => OpenTheory -> m OpenTheory
typeTheoryForExport th = do
    -- Check declarations before discarding them: their annotations can still
    -- constrain function types, even when substitution replaces a pattern
    -- variable by a constant in every call.
    typed <- typeTheory th
    processes <- mapMProcesses (pure . inlineCalls mempty) typed
    definitions <- mapMProcessesDef
      (\p -> pure $ p { _pBody = inlineCalls mempty p._pBody }) processes
    pure $ definitions { _thyItems = filter keepDefinition definitions._thyItems }
  where
    expanded = S.fromList [p._pName | p <- theoryProcessDefs th,
                          isNothing p._pVars || hasPatternParameter p]
    hasPatternParameter p =
      let parameters = S.fromList $ map toLVar $ fromMaybe [] p._pVars
      in any ((`S.member` parameters) . toLVar) $ accBindings p._pBody
    keepDefinition (TranslationItem (ProcessDefItem p)) = p._pName `S.notMember` expanded
    keepDefinition _ = True
    -- Preserve call-site annotations; a location in the body overrides the
    -- caller's location, just as it does when traversing the expanded process.
    inlineCalls ann (ProcessAction (ProcessCall name _) here rest)
      | name `S.member` expanded = inlineCalls (ann <> here) rest
    inlineCalls ann (ProcessAction ac here rest) =
      ProcessAction ac (ann <> here) (inlineCalls mempty rest)
    inlineCalls ann (ProcessComb c here left right) =
      ProcessComb c (ann <> here) (inlineCalls mempty left) (inlineCalls mempty right)
    inlineCalls ann (ProcessNull here) = ProcessNull (ann <> here)

-- | Rename a process so that all its names are unique. Returns renamed process
-- p' and substitution such that: let (p',subst) = renameUnique p in apply subst
-- p' equals p
renameUnique :: (Monad m, Apply (Subst Name LVar) ann, GoodAnnotation ann, HasCallStack) =>
    Process ann SapicLVar -> m (Process ann SapicLVar)
renameUnique p = Precise.evalFreshT actualCall initState
    where
        actualCall = renameUnique' emptySubst p
        initState = avoidPreciseVars . map toLVar $ S.toList $ varsProcWithAnnotations p

renameUnique' ::
  (MonadFresh m, Apply (Subst Name LVar) ann, GoodAnnotation ann) =>
  Subst Name LVar -> Process ann SapicLVar -> m (Process ann SapicLVar)
renameUnique' initSubst p = do
        -- Apply the accumulated renaming only at this node. As in the eager
        -- traversal, null annotations are untouched. Newly allocated names
        -- affect only the binding region and its scoped continuation.
        case p of
            ProcessNull _ -> return p
            ProcessAction ac0 ann0 pl -> do
                let ac = apply initSubst ac0
                    ann = apply initSubst ann0
                (subst,inv) <- mkSubst $ bindingsAct ann ac
                let ann' = mappendProcessParsedAnnotation (mempty {backSubstitution = inv}) ann
                let ac' = renameActionBinders subst ac
                pl' <- renameUnique' (subst `compose` initSubst) pl
                return $ ProcessAction ac' ann' pl'
            ProcessComb comb0 ann0 pl pr -> do
                let comb = apply initSubst comb0
                    ann = apply initSubst ann0
                (subst,inv) <- mkSubst $ bindingsComb ann comb
                let ann' = mappendProcessParsedAnnotation (mempty {backSubstitution = inv}) ann
                let comb' = renameCombinatorBinders subst comb
                pl' <- renameUnique' (subst `compose` initSubst) pl
                pr' <- renameUnique' initSubst pr
                return $ ProcessComb comb' ann' pl' pr'
    where
        substFromVarList = substFromList . map (second varTerm)
        -- f v = do v' <- freshSapicLVarCopy v; return (v, v')
        -- we rename based on LVars, not SapicLVars because variables we want to rename are not properly typed yet.
        f v = do
            let lv = toLVar v
            v' <- freshLVar (lvarName lv) (lvarSort lv);
            return (lv, v')
        mkSubst bvars = do -- create substitution renaming all elements of bind' into a fresh variable
                vmap <- mapM f bvars
                return (substFromVarList vmap, substFromVarList $ map swap vmap)

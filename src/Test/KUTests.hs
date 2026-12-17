-- Test the solver directly so that products need not occur in lemma syntax.
module Test.KUTests (tests) where

import qualified Data.DAG.Simple as D
import Data.List (sort, subsequences)
import qualified Data.Map as M
import qualified Data.Set as S
import qualified Extension.Data.Label as L
import Test.HUnit
import Theory.Constraint.Solver.Reduction
import Theory.Constraint.Solver.Simplify
import Theory.Constraint.System
import Theory.Model

tests :: FilePath -> IO Test
tests maude = do
    sig <- toSignatureWithMaude maude (Signature (dhMaudeSig <> msetMaudeSig))
    let ctxt = ProofContext sig emptyClassifiedRules S.empty RawSource [] AvoidInduction
                 Nothing Nothing ExistsSomeTrace "" [] False False True False False
    return $ TestList
        [ TestLabel (show op) $ TestList
          [checkParts ctxt op, checkKD ctxt op, checkGuards ctxt op]
        | op <- [Union, Mult] ]

-- A guard observing every KU should recover the eager closure. Enumerate
-- positions independently, including both copies of 'a'.
checkParts :: ProofContext -> ACSym -> Test
checkParts ctxt op = TestCase $ do
    let i = LVar "i" LSortNode 0
        j = LVar "j" LSortNode 1
        x = LVar "x" LSortMsg 2
        t = lTermToBTerm (varTerm x)
        observe = closeGuarded All [x,j] [Action (varTerm j) (kuFact (varTerm x))]
                               (GAto (EqE t t))
        start = insertLemmas [observe] (emptySystem RawSource False)
        args = ["a","b","c","a"]
        term = fAppAC op . map pubTerm
        parts = filter (not . null) . subsequences
        terms = S.fromList (map term (parts args))
        orders = S.fromList [ (term a, term b) | b <- parts args, a <- parts b, a /= b ]
        solve = insertAction i (kuFact (term args)) >> simplifySystem
    case getDisj (execReduction solve ctxt start (avoid [i,j,x])) of
      [(sys, _)] -> do
        let actions = [(m,k) | (k,_,m) <- allKUActions sys]
            actual = S.fromList [(a,b) | (a,u) <- actions, (b,v) <- actions,
                                          u /= v, alwaysBefore sys u v]
        assertEqual "one witness per group" (S.toList terms) (sort (map fst actions))
        assertEqual "strict inclusion order" orders actual
        -- Each group can allocate its own goal and one per operand.
        -- Ordering existing groups must allocate no further goals.
        let budget = sum [1 + length xs | t' <- S.toList terms, FApp (AC _) xs <- [viewTerm t']]
        assertBool "no duplicate witnesses for ordering" $
            L.get sNextGoalNr sys <= fromIntegral budget
      _ -> assertFailure "expected one simplified system"

-- Without a KU guard, a KD conclusion requires only its own hidden group.
checkKD :: ProofContext -> ACSym -> Test
checkKD ctxt op = TestCase $ do
    let i = LVar "i" LSortNode 0
        kd = LVar "kd" LSortNode 1
        term = fAppAC op . map pubTerm
        whole = term ["a","b","c"]
        part = term ["a","c"]
        recv = Rule (IntrInfo IRecvRule) [] [kdFact part] [] []
        start = L.set sNodes (M.singleton kd recv) (emptySystem RawSource False)
        solve = insertAction i (kuFact whole) >> simplifySystem
    case getDisj (execReduction solve ctxt start (avoid [i,kd])) of
      [(sys, _)] -> do
        let actions = allKUActions sys
        assertEqual "only the demanded group" 5 (length actions)
        case [j | (j,_,m) <- actions, m == part] of
          [j] -> assertBool "KD(part) < KU(part) < KU(whole)" $
                   kd /= j && j /= i && not (D.cyclic (rawLessRel sys))
                   && alwaysBefore sys kd j && alwaysBefore sys j i
          _ -> assertFailure "expected one KU witness for the KD conclusion"
      _ -> assertFailure "expected one simplified system"

-- Count witnesses because enumerating every group gives the same verdict.
checkGuards :: ProofContext -> ACSym -> Test
checkGuards ctxt op = TestCase $ do
    let i = LVar "i" LSortNode 0
        j = LVar "j" LSortNode 1
        x = LVar "x" LSortMsg 2
        y = LVar "y" LSortMsg 3
        args = map pubTerm ["a","b","c","d"]
        whole = fAppAC op args
        part = fAppAC op (map pubTerm ["a","c"])
        guards = [ Action (varTerm j) (kuFact (varTerm x))
                 , EqE (varTerm x) (varTerm y), EqE (varTerm y) part ]
        chain = closeGuarded All [x,y,j] guards gfalse
        sameTime = closeGuarded All [x,j]
            [Action (varTerm j) (kuFact (varTerm x)), Action (varTerm j) (kuFact part)] gfalse
        k = LVar "k" LSortNode 4
        tagged = kuFact (fAppPair (pubTerm "tag", varTerm x))
        pairGuard = closeGuarded All [x,j,k]
            [Action (varTerm j) (kuFact (varTerm x)), Action (varTerm k) tagged] gfalse
        t = lTermToBTerm (varTerm x)
        atWhole = closeGuarded All [x] [Action (varTerm i) (kuFact (varTerm x))]
                    (GAto (EqE t t))
        check label lemma setup expected = do
            let start = insertLemmas [lemma] (emptySystem RawSource False)
                solve = insertAction i (kuFact whole) >> setup >> simplifySystem
            case getDisj (execReduction solve ctxt start (avoid [i,j,k,x,y])) of
              [(sys, _)] -> assertEqual label (sort (whole : args ++ expected))
                                  (sort [m | (_,_,m) <- allKUActions sys])
              _ -> assertFailure "expected one simplified system"
    check "equality chain selects one group" chain (return ()) [part]
    check "a concrete KU binds the shared timepoint" sameTime (return ()) [part]
    check "no hidden groups after contradiction" chain (insertFormula gfalse) []
    check "absent pair rules out wildcard KU" pairGuard (return ()) []
    check "fixed timepoint needs no fresh witness" atWhole (return ()) []

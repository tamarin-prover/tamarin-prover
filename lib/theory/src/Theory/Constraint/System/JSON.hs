{-# LANGUAGE OverloadedStrings #-}
{-# LANGUAGE TemplateHaskell #-}

{-|
   Copyright   : (c) 2016 Dominik Schoop
   License     : GPL v3 (see LICENSE)

   Maintainer  : Dominik Schoop dominik.schoop@hs-esslingen.de
   Portability : GHC only

   Conversion of the graph part of a sequent (constraint system) to a JSON graph format

   ADVISE:
   - DO NOT USE sequentToJSONPretty IN OPERATIONAL MODE.
     Remember to replace sequentToJSONPretty with sequentToJSON in getTheoryGraphR in Handler.hs.
   - The time consuming pretty printing of facts and terms can be disabeled by a parameter of
     sequentToJSONPretty and sequentToJSON. Currently, everything is pretty with sequentToJSONPretty
     and nothing is pretty with sequentToJSON.

   TO DO:
   - generate JSON in non-interactive mode
   - make it work for observational equivalence
   - encode historic information in the graph: sequence of nodes added

   OPEN PROBLEMS:
   - JSON encodePretty converts < and > to "\u003c" and "\u003e"
     ghastly postprocessing has been applied to sequentToJSONPretty
-}

module Theory.Constraint.System.JSON (
    sequentsToJSON,                     
    writeSequentAsJSONToFile,
    sequentsToJSONPretty,
    writeSequentAsJSONPrettyToFile,
    JSONGraph(..),
    JSONGraphs(..),
    goalGraphTarget
  ) where
import           Extension.Data.Label       as L (get)
import           Data.Aeson
import           Data.Aeson.TH
import           Data.Aeson.Encode.Pretty   -- to do pretty printing of JSON
import           Data.Foldable
import qualified Data.Map                   as M
import qualified Data.Set                   as S
import           Data.Maybe
import qualified Data.ByteString            as B
import qualified Data.ByteString.Lazy       as BL
import           Control.Monad.Reader
import           Text.PrettyPrint.Class     -- for Doc and the pretty printing functions 
import           Theory.Constraint.System hiding (Edge, resolveNodeConcFact, resolveNodePremFact)
import qualified Theory.Constraint.System.Graph.Graph as G
import           Theory.Constraint.System.Graph.Graph hiding (defaultOptions)
import           Theory.Model
import           Theory.Constraint.System.Dot (NodeColorMap, nodeColorMap)
import Data.Color (rgbToHex)
import Theory.Constraint.System.Dot (orderAbbreviationsForJSON)
-------------------------------------------------------------------------------------------------
-- Data structure for JSON graphs                                                              --
-- adapted from https://github.com/jsongraph/json-graph-specification                          --
-------------------------------------------------------------------------------------------------

-- | Representation of a term in a JSON graph node.
data JSONGraphNodeTerm = 
  Const String
  | Funct String [JSONGraphNodeTerm] String
  deriving (Show)

-- | Automatically derived instances have unnecessarily many tag-value pairs. 
-- Hence, we have our own here.
-- jgnShow is omitted from the JSON entirely when empty (rather than encoded
-- as ""), since it is only ever populated for outermost terms; this saves
-- bytes on the (much more numerous) nested subterms that carry no jgnShow.
instance FromJSON JSONGraphNodeTerm where
  parseJSON = withObject "JSONGraphNodeTerm" $ \o -> asum [
    Const <$> o .: "jgnConst",
    Funct <$> o .: "jgnFunct" <*> o .: "jgnParams" <*> o .:? "jgnShow" .!= "" ]

instance ToJSON JSONGraphNodeTerm where
  toJSON (Const s) = object [ "jgnConst" .= s ]
  toJSON (Funct f p s) = object $
    [ "jgnFunct"  .= f
    , "jgnParams" .= toJSON p
    ] ++ [ "jgnShow" .= s | not (null s) ]

-- | Representation of a fact in a JSON graph node.
data JSONGraphNodeFact = JSONGraphNodeFact 
  { jgnFactId    :: String
  , jgnFactTag   :: String  -- ^ ProtoFact, FreshFact, OutFact, InFact, KUFact, KDFact, DedFact
  , jgnFactName  :: String  -- ^ Fr, Out, In, !KU, ...
  , jgnFactMult  :: String  -- ^ "!" = persistent, "" = linear
  , jgnFactTerms :: [JSONGraphNodeTerm]
  , jgnFactShow  :: String
  } deriving (Show)

-- | Representation of meta data of a JSON graph node.
data JSONGraphNodeMetadata = JSONGraphNodeMetadata 
  { jgnPrems :: [JSONGraphNodeFact]
  , jgnActs  :: [JSONGraphNodeFact]
  , jgnConcs :: [JSONGraphNodeFact]
  } deriving (Show)

-- | Representation of a node of a JSON graph.
data JSONGraphNode = JSONGraphNode 
  { jgnId :: String
  , jgnType :: String
  , jgnLabel :: String
  , jgnMetadata :: Maybe JSONGraphNodeMetadata
  , jgnColor :: Maybe String
  , jgnCollapsed :: Bool  -- ^ The node also stands for hidden adversary steps (level 3). Only output if True.
  } deriving (Show)

-- | Representation of an edge of a JSON graph.
data JSONGraphEdge = JSONGraphEdge 
  { jgeSource :: String
  , jgeRelation :: String
  , jgeTarget :: String
  ,jgeColor ::  String
  , jgeCollapsed :: Bool  -- ^ The edge replaces hidden adversary steps and targets a node, not a premise. Only output if True.
  } deriving (Show)

-- | Representation of a cluster of a JSON graph.
data JSONGraphCluster = JSONGraphCluster 
  { jgcName :: String
  , jgcNodes :: [JSONGraphNode]
  , jgcEdges :: [JSONGraphEdge]
  } deriving (Show)

-- | Representation of an abbreviation of a JSON graph.
data JSONGraphAbbrev = JSONGraphAbbrev
  { jgaTerm :: JSONGraphNodeTerm
  , jgaAbbrev :: JSONGraphNodeTerm
  , jgaExpansion :: JSONGraphNodeTerm
  } deriving (Show)

-- | Representation of a JSON graph.
data JSONGraph = JSONGraph 
  { jgDirected :: Bool
  , jgType :: String
  , jgLabel :: String
  , jgNodes :: [JSONGraphNode]
  , jgEdges :: [JSONGraphEdge]
  , jgClusters :: [JSONGraphCluster]
  , jgAbbrevs :: [JSONGraphAbbrev]
  } deriving (Show)

-- | Representation of a collection of JSON graphs.
data JSONGraphs = JSONGraphs 
    {
      graphs :: [JSONGraph]
    } deriving (Show)

-- | Derive ToJSON and FromJSON. 
concat <$> mapM (deriveJSON defaultOptions) [''JSONGraphNodeFact, ''JSONGraphNodeMetadata, ''JSONGraphCluster, ''JSONGraphAbbrev, ''JSONGraphs]

-- Some JSON graph exports omit the presentation-only edge color. The frontend
-- already treats an empty color as the default black, so accept that format too.
instance FromJSON JSONGraphEdge where
  parseJSON = withObject "JSONGraphEdge" $ \o -> JSONGraphEdge
      <$> o .: "jgeSource"
      <*> o .: "jgeRelation"
      <*> o .: "jgeTarget"
      <*> o .:? "jgeColor" .!= ""
      <*> o .:? "jgeCollapsed" .!= False

instance ToJSON JSONGraphEdge where
  toJSON (JSONGraphEdge source relation target color collapsed) = object $
      [ "jgeSource" .= source
      , "jgeRelation" .= relation
      , "jgeTarget" .= target
      , "jgeColor" .= color
      ] ++ [ "jgeCollapsed" .= True | collapsed ]

-- Cluster and abbreviation collections are optional.
instance FromJSON JSONGraph where
  parseJSON = withObject "JSONGraph" $ \o -> JSONGraph
      <$> o .: "jgDirected"
      <*> o .: "jgType"
      <*> o .: "jgLabel"
      <*> o .: "jgNodes"
      <*> o .: "jgEdges"
      <*> o .:? "jgClusters" .!= []
      <*> o .:? "jgAbbrevs" .!= []

instance ToJSON JSONGraph where
  toJSON (JSONGraph directed graphType label nodes edges clusters abbrevs) = object
      [ "jgDirected" .= directed
      , "jgType" .= graphType
      , "jgLabel" .= label
      , "jgNodes" .= nodes
      , "jgEdges" .= edges
      , "jgClusters" .= clusters
      , "jgAbbrevs" .= abbrevs
      ]

-- | Optional fields are not handled correctly with automatically derived instances
-- hence, we have our own here.
instance FromJSON JSONGraphNode where
  parseJSON = withObject "JSONGraphNode" $ \o -> JSONGraphNode
      <$> o .: "jgnId"
      <*> o .: "jgnType"
      <*> o .: "jgnLabel"
      <*> o .:? "jgnMetadata"
      <*> o .:? "jgnColor"
      <*> o .:? "jgnCollapsed" .!= False

instance ToJSON JSONGraphNode where
  toJSON (JSONGraphNode jgnId' jgnType' jgnLabel' jgnMetadata' jgnColor' jgnCollapsed') = object $ catMaybes
      [ ("jgnId" .=) <$> pure jgnId'
      , ("jgnType" .=) <$> pure jgnType'
      , ("jgnLabel" .=) <$> pure jgnLabel'
      , ("jgnMetadata" .=) <$> jgnMetadata' 
      , ("jgnColor" .=) <$> jgnColor'
      , if jgnCollapsed' then Just ("jgnCollapsed" .= True) else Nothing
      ]

-- | Generation of JSON text from JSON graphs.

-- | Flatten out pretty printed facts from prettyLNFact etc.
cleanString :: [Char] -> [Char]
cleanString [] = []
cleanString (' ':'\n':' ':xs) = cleanString (' ':xs)
cleanString ('\n':xs) = cleanString xs
cleanString (' ':' ':xs) = cleanString (' ':xs)
cleanString (c:xs) = (c:cleanString xs)

-- | Convert output of pretty print functions to string.
pps :: Doc -> String
pps d = cleanString $ render d

-- | EncodePretty encodes '<' as "\u003c" and '>' as "\u003e".
-- This function replaces these escape sequences. Both patterns and both
-- replacements are pure ASCII, so the byte-level rewrite cannot split or
-- corrupt a multi-byte UTF-8 sequence elsewhere in the document.
removePseudoUnicode :: BL.ByteString -> BL.ByteString
removePseudoUnicode =
    BL.fromStrict . replaceAll "\\u003e" ">" . replaceAll "\\u003c" "<" . BL.toStrict
  where
    replaceAll :: B.ByteString -> B.ByteString -> B.ByteString -> B.ByteString
    replaceAll pat rep = go
      where
        go s =
          let (pre, rest) = B.breakSubstring pat s
          in if B.null rest
               then pre
               else pre <> rep <> go (B.drop (B.length pat) rest)

-- | Remove " from start and end of string.
plainstring :: String -> String
plainstring ('\"':s) = reverse $ plainstring $ reverse s
plainstring s = s

-- | Determine the type of rule for a JSON node.
getRuleType :: HasRuleName r => r -> String
getRuleType r
    | isDestrRule r     = "isDestrRule"
    | isConstrRule r    = "isConstrRule"
    | isFreshRule r     = "isFreshRule"
    | isIRecvRule r     = "isIRecvRule"
    | isISendRule r     = "isISendRule"
    | isCoerceRule r    = "isCoerceRule"
    | isIEqualityRule r = "isIEqualityRule"
    | isPubConstrRule r = "isPubConstrRule"
    | isNatConstrRule r = "isNatConstrRule"
    | isIntruderRule r  = "isIntruderRule"
    | isProtocolRule r  = "isProtocolRule"
    | otherwise         = "unknown rule type"

-- | 
-- Bool: determines whether facts etc are also pretty printed
-- Graph: Graph to be dumped to JSON
type RJSON a = Reader (Bool, Graph) a

getPretty :: RJSON Bool
getPretty = do
  (pretty, _) <- ask
  return pretty

getGraph :: RJSON Graph
getGraph = do
  (_, graph) <- ask
  return graph

-- | Generate the JSON data structure from a term.
-- | "instance Show a" in Raw.hs served as example.
-- Only the outermost term gets a populated jgnShow field (the full
-- pretty-printed string of that term); nested subterms always get "".
-- This is safe because the pretty string of the outermost term already
-- contains the textual representation of every subterm, and consumers
-- reconstruct subterm display strings from the term structure itself
-- rather than reading jgnShow on nested terms.
lntermToJSONGraphNodeTerm :: Bool -> LNTerm -> JSONGraphNodeTerm
lntermToJSONGraphNodeTerm pretty = go True
  where
    go :: Bool -> LNTerm -> JSONGraphNodeTerm
    go outermost t =
        case viewTerm t of
          Lit l -> Const (show l)
          FApp (NoEq (s,_)) [] 
                -> Funct (plainstring $ show s) [] res
          FApp (NoEq (s,_)) as 
                -> Funct (plainstring $ show s) (map (go False) as) res
          FApp (AC o) as       
                -> Funct (show o) (map (go False) as) res
          _     -> Const ("unknown term type: " ++ show t)
      where 
        res = case pretty && outermost of 
                True -> show t
                False -> "" 

-- | Generate the JSON data structure for items such as facts and actions. 
itemToJSONGraphNodeFact :: Bool -> String -> LNFact -> JSONGraphNodeFact
itemToJSONGraphNodeFact pretty id' f =
     JSONGraphNodeFact { jgnFactId    = id'
                       , jgnFactTag   = case isProtoFact f of
                                          True  -> "ProtoFact"
                                          False -> show (factTag f)
                       , jgnFactName  = showFactTag $ factTag f
                       , jgnFactMult  = case factTagMultiplicity $ factTag f of
                                          Linear     -> ""
                                          Persistent -> "!"
                       , jgnFactTerms = map (lntermToJSONGraphNodeTerm pretty) (factTerms f)
                       , jgnFactShow  = case pretty of
                                          True  -> pps $ prettyLNFact f
                                          False -> ""
                       }
-- | The JSON id of a premise: @<node id>:p<premise index>@.
premFactId :: NodePrem -> String
premFactId (n, PremIdx idx) = show n ++ ":p" ++ show idx

-- | The JSON id of a conclusion: @<node id>:c<conclusion index>@.
concFactId :: NodeConc -> String
concFactId (n, ConcIdx idx) = show n ++ ":c" ++ show idx

-- | Each unsolved action has its own goal number, even at a shared timepoint.
actionFactId :: System -> NodeId -> LNFact -> String
actionFactId sys i fa = show i ++ ":a" ++ show (L.get gsNr status)
  where
    status = L.get sGoals sys M.! ActionG i fa

-- | The JSON id of the premise or unsolved action a proof method solves.
goalGraphTarget :: System -> Goal -> Maybe String
goalGraphTarget _   (PremiseG prem _) = Just (premFactId prem)
goalGraphTarget _   (ChainG _ prem)   = Just (premFactId prem)
goalGraphTarget sys (ActionG i fa)    = Just (actionFactId sys i fa)
goalGraphTarget _   _                 = Nothing

-- | Generate JSONGraphNode from a node of an abstract graph. (metadata part)
-- Facts and actions as are represented as metadata to keep close to the original JSON graph schema.
nodeToJSONGraphNodeMetadata :: Bool -> (NodeId, RuleACInst) -> JSONGraphNodeMetadata
nodeToJSONGraphNodeMetadata pretty (n, ru) =
    JSONGraphNodeMetadata { jgnPrems = indexedFacts (\i -> premFactId (n, PremIdx i)) rPrems
                          , jgnActs  = map (itemToJSONGraphNodeFact pretty "action") $ L.get rActs ru
                          , jgnConcs = indexedFacts (\i -> concFactId (n, ConcIdx i)) rConcs
                          }
  where
    indexedFacts factId facts =
      zipWith (itemToJSONGraphNodeFact pretty . factId) [0..] (L.get facts ru)

-- | Generate JSONGraphNode from a node of an abstract graph.
graphNodeToJSONGraphNode :: Node -> NodeColorMap -> RJSON JSONGraphNode
graphNodeToJSONGraphNode node nodeColorMap = do
  pretty <- getPretty
  graph <- getGraph
  let nid = get nNodeId node
      nodeType = get nNodeType node
  case nodeType of
    SystemNode ru -> 
      return $ JSONGraphNode 
                { jgnId = show nid
                , jgnType = getRuleType ru
                , jgnLabel = getRuleName ru
                , jgnMetadata = Just (nodeToJSONGraphNodeMetadata pretty (nid, ru))
                , jgnColor = fmap rgbToHex (M.lookup (get rInfo ru) nodeColorMap)
                , jgnCollapsed = nid `S.member` get grCollapsed (get gRepr graph)
                }
    UnsolvedActionNode facts -> 
      return $ JSONGraphNode 
                { jgnId = show nid
                , jgnType     = "unsolvedActionAtom"
                , jgnLabel    = if pretty 
                                then pps $ fsep $ punctuate comma $ map prettyLNFact facts
                                else ""
                , jgnMetadata = 
                    Just JSONGraphNodeMetadata 
                      { jgnPrems = []
                      , jgnActs  = map (\fa -> itemToJSONGraphNodeFact pretty (actionFactId (get gSystem graph) nid fa) fa) facts
                      , jgnConcs = [] 
                      }
                , jgnColor = Nothing
                , jgnCollapsed = False
               }    
               
    LastActionAtom -> 
      return $ JSONGraphNode 
                { jgnId = show nid
                , jgnType = "lastAtom"
                , jgnLabel = show nid
                , jgnMetadata = Nothing 
                 , jgnColor = Nothing
                , jgnCollapsed = False
                }
    {-|
      Generate a JSONGraphNode for those nodes in sEdges that are not present in sNodes. 
      This might occur in the case distinctions shown in the GUI.
      Since a fact is missing, the id is encoded as jgnFactId, could also be done directly in jgnId.
    -}
    MissingNode (Left conc) -> 
      -- a.d. TODO JSON ignores conc and always sets conclusion id to c0. Is that intended behavior?
      return $ JSONGraphNode 
        { jgnId = show nid
        , jgnType = "missingNodeConc"
        , jgnLabel = ""
        , jgnMetadata = 
            Just JSONGraphNodeMetadata 
              { jgnPrems = []
              , jgnActs  = []
              , jgnConcs = 
                  [ JSONGraphNodeFact 
                      { jgnFactId    = concFactId (nid, ConcIdx 0)
                      , jgnFactTag   = ""
                      , jgnFactName  = ""
                      , jgnFactMult  = ""
                      , jgnFactTerms = []   
                      , jgnFactShow  = ""
                      }
                  ]
              }
               , jgnColor = Nothing
               , jgnCollapsed = False
        }
    MissingNode (Right prem) -> 
      return $ JSONGraphNode 
        { jgnId = show nid
        , jgnType = "missingNodePrem"
        , jgnLabel = ""
        , jgnMetadata = 
            Just JSONGraphNodeMetadata 
              { jgnPrems = 
                  [ JSONGraphNodeFact 
                      { jgnFactId    = premFactId (nid, PremIdx 0)
                      , jgnFactTag   = ""
                      , jgnFactName  = ""
                      , jgnFactMult  = ""
                      , jgnFactTerms = []
                      , jgnFactShow = ""
                      }
                  ] 
              , jgnActs  = []
              , jgnConcs = []
              }
               , jgnColor = Nothing
               , jgnCollapsed = False
        }


-- | The facts at the ends of an edge. For a collapsed edge, these are the facts
-- of the edge it replaces.
edgeFacts :: Edge -> Graph -> [LNFact]
edgeFacts edge graph = case edge of
    SystemEdge (src, tgt)       -> catMaybes [resolveNodePremFact tgt graph, resolveNodeConcFact src graph]
    UnsolvedChain (src, tgt)    -> catMaybes [resolveNodePremFact tgt graph, resolveNodeConcFact src graph]
    CollapsedEdge (src, tgt) _  -> catMaybes [resolveNodePremFact tgt graph, resolveNodeConcFact src graph]
    LessEdge _                  -> []

-- | Determine the type of an edge from the facts at its ends.
getRelationType :: [LNFact] -> String
getRelationType facts
  | any isKFact facts          = "KFact"
  | any isPersistentFact facts = "PersistentFact"
  | any isProtoFact facts      = "ProtoFact"
  | otherwise                  = "default"

-- | To determine the color of the edge based on Reason and Fact type.
colorEdge :: Edge -> Graph -> String
colorEdge edge graph = case edge of
    UnsolvedChain _ -> "green"
    LessEdge atom -> toColor (get laReason atom)
       where
        toColor :: Reason -> String
        toColor r = case r of
            Adversary      -> "red"
            Formula        -> "black"
            Fresh          -> "blue3"
            InjectiveFacts -> "purple"
            NormalForm     -> "darkorange3"
    _ | any isKFact facts          -> "orangered2"
      | any isPersistentFact facts -> "gray50"
      | any isProtoFact facts      -> "black"
      | otherwise                  -> "gray30"
  where
    facts = edgeFacts edge graph

-- | Generate JSONGraphEdge from an edge of a abstract graph. 
-- Added a new type to handle the color of the edge.
graphEdgeToJSONGraphEdge :: Edge -> RJSON JSONGraphEdge
graphEdgeToJSONGraphEdge edge@(SystemEdge (src, tgt)) = do
  graph <- getGraph
  return $ JSONGraphEdge { jgeSource = concFactId src
                , jgeTarget = premFactId tgt
                , jgeRelation = getRelationType (edgeFacts edge graph)
                , jgeColor = colorEdge edge graph
                , jgeCollapsed = False
                }

graphEdgeToJSONGraphEdge edge@(CollapsedEdge (src, _) tid) = do
  graph <- getGraph
  return $ JSONGraphEdge { jgeSource = concFactId src
                , jgeTarget = show tid
                , jgeRelation = getRelationType (edgeFacts edge graph)
                , jgeColor = colorEdge edge graph
                , jgeCollapsed = True
                }

graphEdgeToJSONGraphEdge (LessEdge (LessAtom src tgt reason)) = do
  graph <- getGraph
  return $ JSONGraphEdge { jgeSource = show src
                , jgeRelation = "LessAtoms"
                , jgeTarget = show tgt
                , jgeColor = colorEdge (LessEdge (LessAtom src tgt reason)) graph
                , jgeCollapsed = False
                }
graphEdgeToJSONGraphEdge (UnsolvedChain (src, tgt)) = do
  graph <- getGraph
  return $ JSONGraphEdge { jgeSource = concFactId src
                , jgeTarget = premFactId tgt
                , jgeRelation = "unsolvedChain"
                , jgeColor = colorEdge (UnsolvedChain (src, tgt)) graph
                , jgeCollapsed = False
                }

-- | Generate JSONGraphCluster from a cluster of an abstract graph.
graphClusterToJSONGraphCluster :: Cluster -> NodeColorMap -> RJSON JSONGraphCluster 
graphClusterToJSONGraphCluster cluster nodeColorMap = do
  jnodes <- mapM (\n -> graphNodeToJSONGraphNode n nodeColorMap) $ get cNodes cluster
  jedges <- mapM graphEdgeToJSONGraphEdge $ get cEdges cluster
  return $ JSONGraphCluster 
    { jgcName = get cName cluster
    , jgcNodes = jnodes
    , jgcEdges = jedges
    }

-- | Generate JSONGraphAbbrev from an abbreviation of an abstract graph.
graphAbbrevtoJSONGraphAbbrev :: (LNTerm, (LNTerm, LNTerm)) -> RJSON JSONGraphAbbrev
graphAbbrevtoJSONGraphAbbrev (term, (abbrev, recursiveExpansion)) = do
  pretty <- getPretty
  return JSONGraphAbbrev
    { jgaTerm = lntermToJSONGraphNodeTerm pretty term
    , jgaAbbrev = lntermToJSONGraphNodeTerm pretty abbrev
    , jgaExpansion = lntermToJSONGraphNodeTerm pretty recursiveExpansion
    }


-- | Generate JSON graph(s) data structure from an abstract graph.
sequentToJSONGraph :: String     -- ^ label of graph
                   -> NodeColorMap
                   -> RJSON JSONGraph
sequentToJSONGraph label nodeColorMap = do
  graph <- getGraph
  let repr = get gRepr graph 
  jnodes <- mapM (\n -> graphNodeToJSONGraphNode n nodeColorMap) (L.get grNodes repr)
  jedges <- mapM graphEdgeToJSONGraphEdge (L.get grEdges repr)
  jclusters <- mapM (\n -> graphClusterToJSONGraphCluster n nodeColorMap) (L.get grClusters repr)
  let orderedAbbrevs = orderAbbreviationsForJSON (get gAbbreviations graph)
  jabbrevs <- mapM graphAbbrevtoJSONGraphAbbrev orderedAbbrevs
  return $ JSONGraph 
            { jgDirected = True
            , jgType  = "Tamarin prover constraint system"
            , jgLabel = label
            , jgNodes = jnodes
            , jgEdges = jedges
            , jgClusters = jclusters
            , jgAbbrevs = jabbrevs
            } 

sequentsToJSONGraphs :: Bool 
                     -> [(String, Graph, NodeColorMap)] 
                     -> JSONGraphs
sequentsToJSONGraphs pretty systems = 
    let jsonGraphs = map (\(label, graph, colorMap) -> (`runReader` (pretty, graph)) $ sequentToJSONGraph label colorMap) systems in
    JSONGraphs {
      graphs = jsonGraphs
    }

-- | Generate JSON bytestring from an abstract graph.
sequentsToJSON :: GraphOptions -> [(String, System)] -> BL.ByteString
sequentsToJSON graphOptions systems =
  let graphs = map (\(label, system) -> (label, systemToGraph system graphOptions , nodeColorMap (M.elems $ get sNodes system))) systems
      graphJSON = sequentsToJSONGraphs False graphs
  in
    encode graphJSON

-- | NOTE (dschoop): encodePretty encodes < and > as "\u003c" and "\u003e" respectively.
-- The encoding is removed with function removePseudoUnicode since Data.Strings.Util is non-standard.
-- The result stays a (UTF-8 encoded) ByteString all the way to the consumer,
-- which must write it with a byte-oriented writer (e.g. 'BL.writeFile');
-- round-tripping through String would either mangle non-ASCII characters
-- (byte-per-Char unpacking) or depend on the locale encoding.
sequentsToJSONPretty :: GraphOptions -> [(String, System)] -> BL.ByteString
sequentsToJSONPretty graphOptions systems =
  let graphs = map (\(label, system) -> (label, systemToGraph system graphOptions , nodeColorMap (M.elems $ get sNodes system))) systems
      graphJSON = sequentsToJSONGraphs True graphs
  in
    removePseudoUnicode $ encodePretty graphJSON

-- | Generate JSON bytestring from an abstract graph and write to a file.
writeSequentAsJSONToFile :: FilePath -> GraphOptions -> String -> System -> IO ()
writeSequentAsJSONToFile fp graphOptions l se =
  do BL.writeFile fp $ sequentsToJSON graphOptions [(l, se)]

-- | Generate JSON bytestring with pretty formatting from an abstract graph and write to a file.
writeSequentAsJSONPrettyToFile :: FilePath -> GraphOptions -> String -> System -> IO ()
writeSequentAsJSONPrettyToFile fp graphOptions l se =
  do BL.writeFile fp $ sequentsToJSONPretty graphOptions [(l, se)]

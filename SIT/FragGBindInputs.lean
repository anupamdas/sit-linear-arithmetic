import SIT.FragGBindTree
import SIT.FragModalEquation
import SIT.FragNodeItems

/-! # Equation premises for recognition of a fully inspected guard -/
namespace SIT.FragNode.GBind
open Equation Form Words Pass FragLengthGraph
open FragPresentation.GuardWord (Active)
noncomputable section

abbrev P := Option (Option Tree)
abbrev F := Form P
def key (t : Tree) : P := some (some t)
def body : P := none
def tailKey : P := some none
def binderKey := key (.input 0)
abbrev ActiveTest := Graph [0] (coded fun _ => Active)

def literal (k : P) (w : List Tok) : F :=
  all 0 (imp (hole k 0) (Numeral.num 0 (pack w)).embed)

def aside (j : Nat) : F :=
  all 0 (imp (hole (key (.input j)) 0) (neg (hole binderKey 0)))

def equation (act : ActiveTest) : Tree → F
  | .input j => NodeCert.cert act.body (hole (key (.input j)))
  | .lit j => literal (key (.lit j)) (varWord j)
  | .fixed B => literal (key (.fixed B)) (word B)
  | .one d t => eq1 d (key (.one d t)) (key t)
  | .two d t u => eq2 d (key (.two d t u)) (key t) (key u)
  | .three d t u v => eq3 d (key (.three d t u v)) (key t) (key u) (key v)

def Tree.nodes : Tree → List Tree
  | .one d t => .one d t :: t.nodes
  | .two d t u => .two d t u :: (t.nodes ++ u.nodes)
  | .three d t u v => .three d t u v :: (t.nodes ++ u.nodes ++ v.nodes)
  | t => [t]

def rankReq (i : Nat) : Request → Request
  | .sign k b => .sign k b
  | _ => .sign i true

def extras : Request → List Request
  | .matrix => [.well,.absent]
  | _ => []

def guarded : Request → Prop
  | .matrix | .sign _ _ => True
  | _ => False

def inputs (act : ActiveTest) (i : Nat) (t : Tree) (r : Request) : List F :=
  [NodeCert.cert act.body (hole binderKey),
   NodeCert.cert isForm.body (hole tailKey),
   NodeCert.cert isForm.body (hole body),
   NodeCert.cert (test i (rankReq i r)) (hole body),
   eq2 .imp tailKey (key t) body] ++
  (extras r).map (fun s => NodeCert.cert (test i s) (hole tailKey)) ++
  (t.used.filter (· != 0)).map aside ++
  t.nodes.map (equation act)

def raw : F := raw2 .all binderKey tailKey

def target (i : Nat) (r : Request) : F :=
  NodeCert.cert (test i r) ((fol P).atVar 0 raw)

def assumptions (act : ActiveTest) (W : List Nat) (i : Nat) (t : Tree) (r : Request) :=
  (inputs act i t r).map (·.subst (pass W 0))

def output (W : List Nat) (i : Nat) (r : Request) :=
  NodeCert.cert (test i r) ((fol P).atVar 0 (wrapped W raw))
end
end SIT.FragNode.GBind

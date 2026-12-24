import Bridge.QNames
import SIT.SharpNodeGraph
import SIT.FragNodeLayout

/-! # Exact headers and operands of zero-level descriptions -/
namespace SIT.Sharp.Recast.Node
variable [View]
open Form Words
open FragScan.Grammar (slots)
open QNames (wrapped atArg headers word_wrap)

noncomputable def unary (W : List Nat) (d : Tok) (a : Fm) : Fm :=
  wrapped W (ex 2 (conj ((ctor1 d).body) (atArg a 2)))

noncomputable def binary (W : List Nat) (d : Tok) (a b : Fm) : Fm :=
  wrapped W (ex 2 (ex 3 (conj ((ctor d).body) (conj (atArg a 2) (atArg b 3)))))

noncomputable def ternary (W : List Nat) (d : Tok) (a b c : Fm) : Fm :=
  wrapped W (ex 2 (ex 3 (ex 4 (conj ((ctor3 d).body)
    (conj (atArg a 2) (conj (atArg b 3) (atArg c 4)))))))

noncomputable def ref (W : List Nat) (i : Nat) := QNames.desc W (Names.encode i)

noncomputable def desc (W : List Nat) : Fm → Fm
  | .atom (.zero i) => unary W .zero (ref W i)
  | .atom (.eq i j) => binary W .eq (ref W i) (ref W j)
  | .atom (.succ i j) => binary W .succ (ref W i) (ref W j)
  | .atom (.le i j) => binary W .le (ref W i) (ref W j)
  | .atom (.add i j k) => ternary W .add (ref W i) (ref W j) (ref W k)
  | .atom (.mul i j k) => ternary W .mul (ref W i) (ref W j) (ref W k)
  | .hole i _ => nomatch i
  | .imp a b => binary W .imp (desc W a) (desc W b)
  | .iff a b => binary W .iff (desc W a) (desc W b)
  | .neg a => unary W .neg (desc W a)
  | .all i a => binary W .all (ref W i) (desc W a)
  | .bd i j a => ternary W .bd (ref W i) (ref W j) (desc W a)

def binder (x : Nat) : List Tok := [.neg,.all] ++ varWord x ++ [.neg]

noncomputable def header (W : List Nat) (d : Tok) : List Tok :=
  headers W ++ binder 2 ++
  match (slots d).length with
  | 1 => [.neg,.imp] ++ word ((ctor1 d).body) ++ [.neg]
  | 2 => binder 3 ++ [.neg,.imp] ++ word ((ctor d).body) ++ [.neg]
  | _ => binder 3 ++ binder 4 ++ [.neg,.imp] ++ word ((ctor3 d).body) ++ [.neg]

def pre (d : Tok) (i : Nat) : List Tok :=
  (if i+1 < (slots d).length then [.neg] else []) ++
  (if i = 0 then [] else [.neg,.imp]) ++
  [.all,.v,.imp] ++ word (Form.eq 0 ((slots d).length-i+1))

omit [View] in
private theorem var_no_sep (x : Nat) : Tok.sep ∉ varWord x := by
  induction x <;> simp_all [varWord]

omit [View] in
private theorem atom_no_sep (a : Atom) : Tok.sep ∉ atomWord a := by
  cases a <;> simp [atomWord, var_no_sep]

private theorem form_no_sep (a : Fm) : Tok.sep ∉ word a := by
  induction a with
  | hole i => cases i
  | _ => simp_all [word, atom_no_sep, var_no_sep]

omit [View] in
private theorem headers_no_sep (W : List Nat) : Tok.sep ∉ headers W := by
  induction W <;> simp_all [headers,var_no_sep]

noncomputable def layout (W : List Nat) : FragNode.Layout where
  vars := W
  fallback := desc W (Form.eq 0 0)
  header := header W
  pre := pre
  live m d := by
    intro h
    have e := m.R.word_inj (t := []) h
    simp [header,binder] at e
  clean m d := by
    apply FragWord.clean_of_no_sep m.R m.ind
    unfold header
    split <;> simp [binder,form_no_sep,var_no_sep,headers_no_sep]
  preClean m d i := by
    apply FragWord.clean_of_no_sep m.R m.ind
    unfold pre
    split <;> split <;> simp [form_no_sep]

theorem live (W : List Nat) (m : World) (d : Tok) :
    m.R.word ((layout W).header d) ≠ m.stream.empty := by
  intro h
  have e := m.R.word_inj (t := []) h
  simp [layout,header,binder] at e

theorem clean (W : List Nat) (m : World) (d : Tok) :
    m.stream.clean (m.R.word ((layout W).header d)) := by
  apply FragWord.clean_of_no_sep m.R m.ind
  change Tok.sep ∉ header W d
  unfold header
  split <;> simp [binder,form_no_sep,var_no_sep,headers_no_sep]

theorem preClean (W : List Nat) (m : World) (d : Tok) (i : Nat) :
    m.stream.clean (m.R.word ((layout W).pre d i)) := by
  apply FragWord.clean_of_no_sep m.R m.ind
  change Tok.sep ∉ pre d i
  unfold pre
  split <;> split <;> simp [form_no_sep]

variable (W : List Nat) (d : Tok)

theorem word_unary (h : (slots d).length = 1) (a : Fm) :
    word (unary W d a) = (layout W).header d ++ (layout W).pre d 0 ++ word a := by
  rw [unary,word_wrap]
  simp [layout,header,pre,h,binder,ex,conj,word,atArg,Logic.atVar,fol,List.append_assoc,varWord]

theorem word_binary (h : (slots d).length = 2) (a b : Fm) :
    word (binary W d a b) = (layout W).header d ++ (layout W).pre d 1 ++ word a ++
      (layout W).pre d 0 ++ word b := by
  rw [binary,word_wrap]
  simp [layout,header,pre,h,binder,ex,conj,word,atArg,Logic.atVar,fol,List.append_assoc,varWord]

theorem word_ternary (h : (slots d).length = 3) (a b c : Fm) :
    word (ternary W d a b c) = (layout W).header d ++ (layout W).pre d 2 ++ word a ++
      (layout W).pre d 1 ++ word b ++ (layout W).pre d 0 ++ word c := by
  rw [ternary,word_wrap]
  simp [layout,header,pre,h,binder,ex,conj,word,atArg,Logic.atVar,fol,List.append_assoc,varWord]

end SIT.Sharp.Recast.Node

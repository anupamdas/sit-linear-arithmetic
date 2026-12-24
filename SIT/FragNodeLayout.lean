import SIT.FragNodeTruth

/-!
# Printing the description table one row at a time

Each argument contributes one child description, preceded by a fixed
string for its slot. A formula description is read from the table. A
name description is supplied by a separate wrapped-name relation.
-/
namespace SIT.FragNode
open FragScan FragScan.Grammar Form Words
open FragTable (Model)
open FragName.Templates (atArg headers word_wrap)

structure Layout where
  vars : List Nat
  fallback : Fm
  header : Tok → List Tok
  pre : Tok → Nat → List Tok
  live : ∀ (m : Model) d, m.R.word (header d) ≠ m.stream.empty
  clean : ∀ (m : Model) d, m.stream.clean (m.R.word (header d))
  preClean : ∀ (m : Model) d i, m.stream.clean (m.R.word (pre d i))

namespace Layout
variable (L : Layout)

def overhead (d : Tok) : List Bool → Nat
  | [] => 0
  | _ :: bs => (L.pre d bs.length).length + overhead d bs

def width (d : Tok) := (L.header d).length + L.overhead d (slots d)

def cost (C : Nat) := L.fallback.len + C + (formTags.map L.width).sum

theorem width_le (C : Nat) {d : Tok} (hd : d ∈ formTags) : L.width d ≤ L.cost C := by
  have le : ∀ ds : List Tok, d ∈ ds → L.width d ≤ (ds.map L.width).sum := by
    intro ds
    induction ds with
    | nil => simp
    | cons a ds ih =>
      rw [List.map_cons,List.sum_cons]
      intro h
      rcases List.mem_cons.mp h with rfl|h
      · exact Nat.le_add_right _ _
      · exact Nat.le_trans (ih h) (Nat.le_add_left _ _)
  exact Nat.le_trans (le _ hd) (Nat.le_add_left _ _)

variable {m : Model} (N : m.R.Word → m.R.Word → Prop) (t : m.R.Word)
def input (b : Bool) (a z : m.R.Word) : Prop :=
  if b then tallies.form m a ∧ m.stream.lookup t a z
  else N a z

def parts (d : Tok) : List Bool → m.R.Word → m.R.Word → Prop
  | [], x, y => x = m.stream.empty ∧ y = m.stream.empty
  | b :: bs, x, y =>
    ∃ a u, x = a ⋄ u ∧ ∃ z v, y = m.R.word (L.pre d bs.length) ⋄ z ⋄ v ∧
       input N t b a z ∧ parts d bs u v

def node (a b : m.R.Word) :=
  ∃ d ∈ formTags, ∃ x y, a = m.R.word [d] ⋄ x ∧ b = m.R.word (L.header d) ⋄ y ∧
    L.parts N t d (slots d) x y


end Layout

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

private theorem var_no_sep (x : Nat) : Tok.sep ∉ varWord x := by
  induction x <;> simp_all [varWord]

private theorem atom_no_sep (a : Atom) : Tok.sep ∉ atomWord a := by
  cases a <;> simp [atomWord, var_no_sep]

private theorem form_no_sep (a : Fm) : Tok.sep ∉ word a := by
  induction a with
  | hole i => cases i
  | _ => simp_all [word, atom_no_sep, var_no_sep]

private theorem headers_no_sep (W : List Nat) : Tok.sep ∉ headers W := by
  induction W <;> simp_all [headers,var_no_sep]

noncomputable def layout (W : List Nat) : Layout where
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

end SIT.FragNode

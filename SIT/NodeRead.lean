import SIT.NodeLayout
import SIT.BodyRead

/-!
# The final row of the structural description table

The induction below is on the fixed standard target only. Every child
read comes from an actual earlier occurrence in the checked table.
The unary name trace fixes the literal description of each name.
-/

namespace SIT.NodeLayout
open Words Semantics.RingOps Scan BodyPass.Layout
open Scan.Grammar (Tallies slots)
open Param (Model)
open ModelMark.Grammar (imp_child iff_child neg_child all_child bd_child)

variable {T : Tallies} {m : Model} {n : m.D} {t p b : m.R.Word}
    {W : List Nat} {k i : Nat}

private theorem token (m : Model) (d : Tok) (ts : List Tok) :
    m.R.word (d :: ts) = m.R.word [d] ⋄ m.R.word ts := m.R.word_append m.ind [d] ts

private theorem cat (m : Model) (ts us : List Tok) :
    m.R.word (ts ++ us) = m.R.word ts ⋄ m.R.word us := m.R.word_append m.ind ts us

theorem desc_unary (m : Model) (W : List Nat) (d : Tok)
    (h : (slots d).length = 1) (A : Fm) :
    m.R.word (word (unary W d A)) = m.R.word ((layout W).header d) ⋄
      m.R.word ((layout W).pre d 0) ⋄ m.R.word (word A) := by
  simp only [word_unary W d h,List.append_assoc,cat]

theorem desc_binary (m : Model) (W : List Nat) (d : Tok)
    (h : (slots d).length = 2) (A B : Fm) :
    m.R.word (word (binary W d A B)) = m.R.word ((layout W).header d) ⋄
      m.R.word ((layout W).pre d 1) ⋄ m.R.word (word A) ⋄
      m.R.word ((layout W).pre d 0) ⋄ m.R.word (word B) := by
  simp only [word_binary W d h,List.append_assoc,cat]

theorem desc_ternary (m : Model) (W : List Nat) (d : Tok)
    (h : (slots d).length = 3) (A B C : Fm) :
    m.R.word (word (ternary W d A B C)) = m.R.word ((layout W).header d) ⋄
      m.R.word ((layout W).pre d 2) ⋄ m.R.word (word A) ⋄
      m.R.word ((layout W).pre d 1) ⋄ m.R.word (word B) ⋄
      m.R.word ((layout W).pre d 0) ⋄ m.R.word (word C) := by
  simp only [word_ternary W d h,List.append_assoc,cat]

private theorem name_at {u : m.R.Word} {x : Nat}
    (h : (layout W).input T m n t false (m.R.word (varWord x)) u) :
    u = m.R.word (word (ref W x)) := input_name h

private theorem read_atom (a : Atom)
    (h : (layout W).node T m n t (m.R.word (atomWord a)) b) :
    b = m.R.word (word (desc W (.atom a))) := by
  have hn := Word.var_name m.ind m.R
  cases a
  case zero x =>
    rw [atomWord,token] at h
    obtain ⟨u,hu,hb⟩ := node_unary (j := false) h rfl
    rw [desc,desc_unary _ _ _ rfl,← name_at hu,hb]
  case eq x y | succ x y | le x y =>
    rw [atomWord,token,cat] at h
    obtain ⟨u,v,hu,hv,hb⟩ := node_binary (j := false) (l := false) h rfl (hn x)
    rw [desc,desc_binary _ _ _ rfl,← name_at hu,← name_at hv,hb]
  case add x y z | mul x y z =>
    rw [atomWord,token,List.append_assoc,cat,cat] at h
    obtain ⟨u,v,w,hu,hv,hw,hb⟩ :=
      node_ternary (j := false) (l := false) (s := false) h rfl (hn x) (hn y)
    rw [desc,desc_ternary _ _ _ rfl,← name_at hu,← name_at hv,← name_at hw,hb]

theorem read_standard
    (checked : (m.R.stream m.ind).checked (fun r => (layout W).row T m n r k p) t)
    (A : Fm) (mark : T.markGrammar.tree.marked m n p i (m.R.word (word A)))
    (room : i + A.len ≤ k)
    (lookup : (m.R.stream m.ind).lookup t (m.R.word (word A)) b) :
    b = m.R.word (word (desc W A)) := by
  have hn := Word.var_name m.ind m.R
  induction A generalizing i b with
  | hole u => cases u
  | atom a => exact read_atom a (node_at checked lookup mark (by omega))
  | neg a ih =>
    have node := node_at checked lookup mark (by omega)
    rw [Words.word,token] at node mark
    obtain ⟨u,hu,hb⟩ := node_unary (j := true) node rfl
    obtain ⟨fu,lu⟩ := input_form hu
    have ma := ModelMark.Tree.marked_child mark (neg_child fu)
    rw [Form.len] at room
    rw [desc,desc_unary _ _ _ rfl,← ih ma (by omega) lu,hb]
  | imp a c ia ic | iff a c ia ic =>
    have node := node_at checked lookup mark (by omega)
    rw [Words.word,token,cat] at node mark
    obtain ⟨u,v,hu,hv,hb⟩ := node_binary (j := true) (l := true) node rfl (T.form_word a)
    obtain ⟨fu,lu⟩ := input_form hu
    obtain ⟨fv,lv⟩ := input_form hv
    have ma : T.markGrammar.tree.marked m n p (i+1) (m.R.word (word a)) := by
      first | exact ModelMark.Tree.marked_child mark (imp_child fu fv false)
            | exact ModelMark.Tree.marked_child mark (iff_child fu fv false)
    have mc : T.markGrammar.tree.marked m n p (i+1) (m.R.word (word c)) := by
      first | exact ModelMark.Tree.marked_child mark (imp_child fu fv true)
            | exact ModelMark.Tree.marked_child mark (iff_child fu fv true)
    rw [Form.len] at room
    rw [desc,desc_binary _ _ _ rfl,← ia ma (by omega) lu,← ic mc (by omega) lv,hb]
  | all x a ih =>
    have node := node_at checked lookup mark (by omega)
    rw [Words.word,token,cat] at node mark
    obtain ⟨u,v,hu,hv,hb⟩ := node_binary (j := false) (l := true) node rfl (hn x)
    obtain ⟨fv,lv⟩ := input_form hv
    have ma := ModelMark.Tree.marked_child mark (all_child (hn x) fv)
    rw [Form.len] at room
    rw [desc,desc_binary _ _ _ rfl,← name_at hu,← ih ma (by omega) lv,hb]
  | bd x y a ih =>
    have node := node_at checked lookup mark (by omega)
    rw [Words.word,token,List.append_assoc,cat,cat] at node mark
    obtain ⟨u,v,w,hu,hv,hw,hb⟩ :=
      node_ternary (j := false) (l := false) (s := true) node rfl (hn x) (hn y)
    obtain ⟨fw,lw⟩ := input_form hw
    have ma := ModelMark.Tree.marked_child mark (bd_child (hn x) (hn y) fw)
    rw [Form.len] at room
    rw [desc,desc_ternary _ _ _ rfl,← name_at hu,← name_at hv,← ih ma (by omega) lw,hb]

/-- A depth at least the fixed target length suffices. -/
theorem final_lookup
    (checked : (m.R.stream m.ind).checked (fun r => (layout W).row T m n r k p) t)
    (full : ∀ a, T.markGrammar.tree.marked m n p (k+1) a ↔
      ∃ b, (m.R.stream m.ind).lookup t a b)
    (A : Fm) (room : A.len ≤ k)
    (last : (m.R.stream m.ind).member p (m.R.word (word A))) :
    (m.R.stream m.ind).lookup t (m.R.word (word A)) (m.R.word (word (desc W A))) := by
  obtain ⟨b,hb⟩ := (full _).mp (T.markGrammar.tree.marked_root n _ last)
  have e := read_standard checked A (T.markGrammar.tree.marked_root n 0 last) (by omega) hb
  exact e ▸ hb

end SIT.NodeLayout

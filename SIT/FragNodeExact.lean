import SIT.FragNodeStore
import SIT.FragNodeRead
import SIT.FragGuardMark

/-!
# The final row of the structural description table

The induction below is on the fixed standard target only. Every child
read comes from an actual earlier occurrence in the checked table.
The unary name trace fixes the literal description of each name.
-/

namespace SIT.FragNode
open Words Semantics.RingOps FragScan Layout Marking
open FragScan.Grammar (tallies slots)
open FragTable (Model Tree)
open FragCheck.GuardMark (tree)
open FragTable.Grammar (imp_child iff_child neg_child all_child bd_child)

variable {m : Model} {n : m.D} {t p b : m.R.Word}
    {W : List Nat} {k i : Nat} {N : m.R.Word → m.R.Word → Prop}

private theorem token (m : Model) (d : Tok) (ts : List Tok) :
    m.R.word (d :: ts) = m.R.word [d] ⋄ m.R.word ts := FragWord.word_append m.R m.ind [d] ts

private theorem cat (m : Model) (ts us : List Tok) :
    m.R.word (ts ++ us) = m.R.word ts ⋄ m.R.word us := FragWord.word_append m.R m.ind ts us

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

private theorem name_at (hs : NameStandard m W N) {u : m.R.Word} {x : Nat}
    (h : input N t false (m.R.word (varWord x)) u) :
    u = m.R.word (word (ref W x)) := input_name hs h

private theorem read_atom (hN : NameSound m N) (hs : NameStandard m W N) (a : Atom)
    (h : (layout W).node N t (m.R.word (atomWord a)) b) :
    b = m.R.word (word (desc W (.atom a))) := by
  have hn := FragWord.Word.var_name m.ind m.R
  cases a
  case zero x =>
    rw [atomWord,token] at h
    obtain ⟨u,hu,hb⟩ := node_unary (j := false) h rfl
    rw [desc,desc_unary _ _ _ rfl,← name_at hs hu,hb]
  case eq x y | succ x y | le x y =>
    rw [atomWord,token,cat] at h
    obtain ⟨u,v,hu,hv,hb⟩ := node_binary hN (j := false) (l := false) h rfl (hn x)
    rw [desc,desc_binary _ _ _ rfl,← name_at hs hu,← name_at hs hv,hb]
  case add x y z | mul x y z =>
    rw [atomWord,token,List.append_assoc,cat,cat] at h
    obtain ⟨u,v,w,hu,hv,hw,hb⟩ :=
      node_ternary hN (j := false) (l := false) (s := false) h rfl (hn x) (hn y)
    rw [desc,desc_ternary _ _ _ rfl,← name_at hs hu,← name_at hs hv,← name_at hs hw,hb]

theorem read_standard
    (hN : NameSound m N) (hs : NameStandard m W N)
    (atNode : ∀ {a b}, tree.marked m n p k a → m.stream.lookup t a b → (layout W).node N t a b)
    (A : Fm) (mark : tree.marked m n p i (m.R.word (word A)))
    (room : i + height A ≤ k)
    (lookup : m.stream.lookup t (m.R.word (word A)) b) :
    b = m.R.word (word (desc W A)) := by
  have hn := FragWord.Word.var_name m.ind m.R
  induction A generalizing i b with
  | hole u => cases u
  | atom a => exact read_atom hN hs a (atNode (Tree.marked_mono mark (by omega)) lookup)
  | neg a ih =>
    have node := atNode (Tree.marked_mono mark (by omega)) lookup
    rw [Words.word,token] at node mark
    obtain ⟨u,hu,hb⟩ := node_unary (j := true) node rfl
    obtain ⟨fu,lu⟩ := input_form hu
    have ma := Tree.marked_child mark (neg_child fu)
    rw [height] at room
    rw [desc,desc_unary _ _ _ rfl,← ih ma (by omega) lu,hb]
  | imp a c ia ic | iff a c ia ic =>
    have node := atNode (Tree.marked_mono mark (by omega)) lookup
    rw [Words.word,token,cat] at node mark
    obtain ⟨u,v,hu,hv,hb⟩ := node_binary hN (j := true) (l := true) node rfl (tallies.form_word a)
    obtain ⟨fu,lu⟩ := input_form hu
    obtain ⟨fv,lv⟩ := input_form hv
    have ma : tree.marked m n p (i+1) (m.R.word (word a)) := by
      first | exact Tree.marked_child mark (imp_child fu fv false)
            | exact Tree.marked_child mark (iff_child fu fv false)
    have mc : tree.marked m n p (i+1) (m.R.word (word c)) := by
      first | exact Tree.marked_child mark (imp_child fu fv true)
            | exact Tree.marked_child mark (iff_child fu fv true)
    rw [height] at room
    rw [desc,desc_binary _ _ _ rfl,← ia ma (by omega) lu,← ic mc (by omega) lv,hb]
  | all x a ih =>
    have node := atNode (Tree.marked_mono mark (by omega)) lookup
    rw [Words.word,token,cat] at node mark
    obtain ⟨u,v,hu,hv,hb⟩ := node_binary hN (j := false) (l := true) node rfl (hn x)
    obtain ⟨fv,lv⟩ := input_form hv
    have ma := Tree.marked_child mark (all_child (hn x) fv)
    rw [height] at room
    rw [desc,desc_binary _ _ _ rfl,← name_at hs hu,← ih ma (by omega) lv,hb]
  | bd x y a ih =>
    have node := atNode (Tree.marked_mono mark (by omega)) lookup
    rw [Words.word,token,List.append_assoc,cat,cat] at node mark
    obtain ⟨u,v,w,hu,hv,hw,hb⟩ :=
      node_ternary hN (j := false) (l := false) (s := true) node rfl (hn x) (hn y)
    obtain ⟨fw,lw⟩ := input_form hw
    have ma := Tree.marked_child mark (bd_child (hn x) (hn y) fw)
    rw [height] at room
    rw [desc,desc_ternary _ _ _ rfl,← name_at hs hu,← name_at hs hv,← ih ma (by omega) lw,hb]

/-- A depth at least the fixed target height suffices. -/
theorem final_lookup
    (hN : NameSound m N) (hs : NameStandard m W N)
    (atNode : ∀ {a b}, tree.marked m n p k a → m.stream.lookup t a b → (layout W).node N t a b)
    (full : ∀ a, tree.marked m n p k a →
      ∃ b, m.stream.lookup t a b)
    (A : Fm) (room : height A ≤ k)
    (last : m.stream.member p (m.R.word (word A))) :
    m.stream.lookup t (m.R.word (word A)) (m.R.word (word (desc W A))) := by
  obtain ⟨b,hb⟩ := full _ (tree.marked_root n _ last)
  have e := read_standard hN hs atNode A (tree.marked_root n 0 last) (by omega) hb
  exact e ▸ hb

end SIT.FragNode

namespace SIT.FragNode.Pass
open FragTable (Model Tree)
open FragCheck FragLengthGraph FragPresentation Words
variable {m : Model} {t p a b : m.R.Word} {n : m.D} {W : List Nat} {d i : Nat}

/-- A constructor in the guarded part of the table is available in
the whole table after all later appends. -/
theorem node_at (h : m.stream.checked (row W d m n p) t)
    (l : m.stream.lookup t a b) (hm : GuardMark.marked lengthF p n d a) :
    (layout W).node (Names.graph W m) t a b := by
  obtain ⟨u,hr⟩ := l
  exact Layout.node_extend (node_before h hr hm) (Layout.row_pref hr)

theorem read_standard (h : m.stream.checked (row W d m n p) t)
    (A : Fm) (mark : tree.marked m n p i (m.R.word (word A)))
    (room : i + Marking.height A ≤ d)
    (l : m.stream.lookup t (m.R.word (word A)) b) :
    b = m.R.word (word (desc W A)) :=
  FragNode.read_standard (N := Names.graph W m)
    (fun g => (Names.graph_out g).1) (fun g => Names.graph_standard g)
    (fun hm u => node_at h u (GuardMark.old _ hm)) A mark room l

theorem final_lookup (h : m.stream.checked (row W d m n p) t)
    (full : ∀ a, tree.marked m n p (depth d + 1) a ↔ ∃ b, m.stream.lookup t a b)
    (A : Fm) (room : Marking.height A ≤ d)
    (last : m.stream.member p (m.R.word (word A))) :
    m.stream.lookup t (m.R.word (word A)) (m.R.word (word (desc W A))) := by
  obtain ⟨b,l⟩ := (full _).mp (tree.marked_root n _ last)
  have e := read_standard h A (tree.marked_root n 0 last) (by omega) l
  exact e ▸ l

/-- With the concrete inspection depth, there is no extra size premise
for the fixed conclusion. -/
theorem conclusion {A : Fm}
    (h : m.stream.checked (row W (Marking.depth (extension lengthF) A) m n p) t)
    (full : ∀ a, tree.marked m n p (depth (Marking.depth (extension lengthF) A) + 1) a ↔
      ∃ b, m.stream.lookup t a b)
    (last : m.stream.member p (m.R.word (word A))) :
    m.stream.lookup t (m.R.word (word A)) (m.R.word (word (desc W A))) :=
  final_lookup h full A (by unfold Marking.depth; omega) last

/-- The identical table fixes every occurrence of a printed base axiom. -/
theorem literal_base {A B : Fm}
    (h : m.stream.checked (row W (Marking.depth (extension lengthF) A) m n p) t)
    (full : ∀ a, tree.marked m n p (depth (Marking.depth (extension lengthF) A) + 1) a ↔
      ∃ b, m.stream.lookup t a b)
    (base : B ∈ extension lengthF)
    (line : m.stream.member p (m.R.word (word B))) :
    m.stream.lookup t (m.R.word (word B)) (m.R.word (word (desc W B))) :=
  final_lookup h full B (by have := Pattern.height_mem base; unfold Marking.depth; omega) line

end SIT.FragNode.Pass

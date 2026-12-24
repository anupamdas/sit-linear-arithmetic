import SIT.LiftEnd
import SIT.UniformRows
import SIT.ReplayPolynomial

/-!
# Bounded graph of the actual lift from a table of descriptions

The value is read from the unique row for a literal formula word.
The total function uses the empty word only outside this domain, which
does not include any processed line of a completed table. Its entire
graph is bounded, including the out-of-domain case.
-/

namespace SIT.WordReplay
open Semantics RingOps Words UniformB Scan
open Param (Model Ctx WFun)

variable {m : Model} {table a b : m.R.Word} {Γ : Ctx} {tbl key : WFun Γ}

def Present (table a : m.R.Word) :=
  let S := m.R.stream m.ind
  S.uniqueKeys table ∧ ∃ b, S.lookup table a b

noncomputable def read (table a : m.R.Word) : m.R.Word := by
  classical
  exact if h : Present table a then Classical.choose h.2 else (m.R.stream m.ind).empty

theorem read_hit (h : (m.R.stream m.ind).uniqueKeys table)
    (e : (m.R.stream m.ind).lookup table a b) : read table a = b := by
  have p : Present table a := ⟨h,_,e⟩
  rw [read,dif_pos p]
  obtain ⟨r,hr⟩ := Classical.choose_spec p.2
  obtain ⟨s,hs⟩ := e
  exact (h r s _ _ _ hr hs).2

theorem read_iff (table a b : m.R.Word) :
    let S := m.R.stream m.ind
    (S.uniqueKeys table ∧ S.lookup table a b ∨ ¬ Present table a ∧ S.empty = b) ↔
      read table a = b := by
  intro S
  constructor
  · rintro (⟨h,e⟩|⟨h,rfl⟩)
    · exact read_hit h e
    · rw [read,dif_neg h]
  · rintro rfl
    by_cases h : Present table a
    · rw [read,dif_pos h]
      exact Or.inl ⟨h.1,Classical.choose_spec h.2⟩
    · rw [read,dif_neg h]
      exact Or.inr ⟨h,rfl⟩

theorem present_def (k : Constants Γ) (ht : WNum Γ tbl) (ha : WNum Γ key) :
    Pred Γ (fun m x => Present (tbl m x) (key m x)) := by
  refine (ht.uniqueKeys k).and ?_
  refine Pred.congr (p := fun m x => ∃ b : m.R.Word, m.M.le b.scale (tbl m x).scale ∧
    (m.R.stream m.ind).lookup (tbl m x) (key m x) b) ?_ ?_
  · apply Pred.exWord k ht.scale
    intro Δ ρ e b hb
    exact (ht.lift e).lookup (ha.lift e) hb (k.lift e)
  · intro m x
    exact ⟨fun ⟨b,_,h⟩ => ⟨b,h⟩,fun ⟨b,r,h⟩ =>
      ⟨b,(Word.row_bounds m.ind h).2.2,r,h⟩⟩

theorem read_graph (k : Constants Γ) (ht : WNum Γ tbl) (ha : WNum Γ key) :
    WordGraph Γ (fun m x => read (tbl m x) (key m x)) := by
  constructor
  intro Δ ρ e b hb
  refine Pred.congr ?_ (fun m x => read_iff (tbl m (ρ m x)) (key m (ρ m x)) (b m x))
  have kk := k.lift e
  exact (((ht.lift e).uniqueKeys kk).and ((ht.lift e).lookup (ha.lift e) hb kk)).or
    (((present_def k ht ha).lift e).neg.and (kk.empty.eq hb))

def liftWord (t : Graph.Test) (d : m.R.Word) : m.R.Word :=
  m.R.word [.all,.v,.imp] ⋄ d ⋄ m.R.word (word (provAt t))

noncomputable def tableLift (t : Graph.Test) (table a : m.R.Word) :=
  liftWord t (read table a)

theorem liftWord_standard (t : Graph.Test) (m : Model) (D : Fm) :
    liftWord t (m.R.word (word D)) = m.R.word (word (star t D)) := by
  change liftWord t (m.R.word (word D)) =
    m.R.word ([.all,.v,.imp] ++ (word D ++ word (provAt t)))
  rw [m.R.word_append m.ind,m.R.word_append m.ind]
  rfl

theorem tableLift_hit (t : Graph.Test) (h : (m.R.stream m.ind).uniqueKeys table)
    (e : (m.R.stream m.ind).lookup table a b) : tableLift t table a = liftWord t b := by
  rw [tableLift,read_hit h e]

theorem tableLift_standard (t : Graph.Test) (D : Fm) (h : (m.R.stream m.ind).uniqueKeys table)
    (e : (m.R.stream m.ind).lookup table a (m.R.word (word D))) :
    tableLift t table a = m.R.word (word (star t D)) := by
  rw [tableLift_hit t h e,liftWord_standard]

theorem tableLift_def (t : Graph.Test) (k : Constants Γ) (ht : WNum Γ tbl) :
    LiftDef Γ (fun m x => tableLift t (tbl m x)) := by
  intro Δ ρ e a ha
  have kk := k.lift e
  exact WordGraph.cat kk (WordGraph.word kk [.all,.v,.imp])
    (WordGraph.cat kk (read_graph kk (ht.lift e) ha) (WordGraph.word kk (word (provAt t))))

theorem standard_scale (m : Model) (xs : List Tok) :
    (m.R.word xs).scale = power m (m.R.emb 16) xs.length := by
  rw [m.R.word_scale,Header.scale,power_emb]

def overhead (t : Graph.Test) := 3 + (word (provAt t)).length + 1

theorem liftWord_weight (t : Graph.Test) (b : m.R.Word) :
    ModelMark.weight m (liftWord t b) =
      m.R.mulFn b.scale (power m (m.R.emb 16) (overhead t)) := by
  simp only [liftWord,ModelMark.weight,scaleJoin,standard_scale,overhead,
    ModelMark.power_add]
  rw [← m.R.mul_assoc _ b.scale,m.R.mul_comm _ b.scale]
  simp only [List.length_cons,List.length_nil,power,m.R.one_mul,m.R.mul_assoc]

theorem liftWord_cost (t : Graph.Test) {C : Nat}
    (e : m.M.le b.scale (power m (ModelMark.weight m a) C)) :
    m.M.le (ModelMark.weight m (liftWord t b))
      (power m (ModelMark.weight m a) (C + overhead t)) := by
  rw [liftWord_weight,ModelMark.power_add]
  have h := m.R.mul_le_mul_right (m.R.emb 16) (ModelMark.word_one a)
  rw [m.R.one_mul] at h
  exact m.R.mul_le_mul e (power_mono h _)

end SIT.WordReplay

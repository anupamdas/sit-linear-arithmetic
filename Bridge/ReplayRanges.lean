import Bridge.ReplayRun
import SIT.SharpSlotLines

/-! # Two disjoint output ranges for every printed input line -/
namespace SIT.Sharp.Recast.Padded
open Sharp.Padded
variable [View]
open Semantics
noncomputable section
variable {m : World} {p r a q b : m.R.Word} {k : Nat}

abbrev Rows (m : World) := m.R.Word → m.R.Word → m.R.Word → Prop

def width (k : Nat) (a : m.R.Word) := m.O.mul (m.R.emb k) (m.O.succ (m.h.size a))

def middle (k : Nat) (r a : m.R.Word) := m.O.add (offset (k+k) r) (width k a)

def tape (p : m.R.Word) (k : Nat) (U V : Rows m) : Script m := fun i j w =>
  ∃ r a, m.stream.segment p r a ∧
    ((i = offset (k+k) r ∧ j = middle k r a ∧ U r a w) ∨
     (i = middle k r a ∧ j = offset (k+k) (m.stream.push r a) ∧ V r a w))

def Fits (p : m.R.Word) (k : Nat) (U : Rows m) :=
  ∀ {r a}, m.stream.segment p r a → ∀ {v}, U r a v → m.O.le (m.h.size v) (width k a)

def Unique (p : m.R.Word) (U : Rows m) :=
  ∀ {r a}, m.stream.segment p r a → ∀ {v w}, U r a v → U r a w → v = w

omit [View] in
theorem size_push (r a : m.R.Word) :
    m.h.size (m.stream.push r a) = m.O.add (m.h.size r) (m.O.succ (m.h.size a)) := by
  change m.h.size ((r ⋄ a) ⋄ m.R.word [.sep]) = _
  rw [size_cat,size_cat,size_token,m.h.add_eq,m.h.add_eq,m.h.emb_one,m.h.discrete.add_assoc]
  rfl

omit [View] in
theorem next_offset (k : Nat) (r a : m.R.Word) :
    offset (k+k) (m.stream.push r a) = m.O.add (middle k r a) (width k a) := by
  unfold middle offset width
  rw [size_push,m.h.discrete.mul_add]
  have e (x : m.D) : m.O.mul (m.R.emb (k+k)) x =
      m.O.add (m.O.mul (m.R.emb k) x) (m.O.mul (m.R.emb k) x) := by
    rw [← m.h.mul_eq,← m.R.add_emb,m.R.add_mul,m.h.mul_eq,m.h.add_eq]
  rw [e (m.O.succ _),m.h.discrete.add_assoc]

omit [View] in
private theorem prior (f : m.stream.segment p r a) (g : m.stream.segment p q b)
    (h : ¬m.O.le (m.h.size (m.stream.push r a)) (m.h.size q)) :
    m.O.le (m.h.size q) (m.h.size r) := by
  obtain ⟨v,e⟩ := g.2.2
  rw [m.stream.assoc,m.stream.assoc] at e
  rw [e] at f
  rcases m.stream.segment_split g.1 f with f|⟨t,rt,_⟩
  · exact (h ((size_le ..).mpr (Pref.le f.2.2))).elim
  rw [rt]
  change m.O.le _ (m.h.size (q ⋄ t))
  rw [size_cat,m.h.add_eq]
  exact le_add m.h _ _

omit [View] in
theorem line_order (f : m.stream.segment p r a) (g : m.stream.segment p q b) :
    m.O.le (m.h.size (m.stream.push r a)) (m.h.size q) ∨
    m.O.le (m.h.size (m.stream.push q b)) (m.h.size r) ∨ r=q ∧ a=b := by
  by_cases h : m.O.le (m.h.size (m.stream.push r a)) (m.h.size q)
  · exact .inl h
  by_cases e : m.O.le (m.h.size (m.stream.push q b)) (m.h.size r)
  · exact .inr (.inl e)
  have eq := m.h.discrete.antisymm (prior g f e) (prior f g h)
  obtain ⟨u,hu⟩ := Chronological.before f
  obtain ⟨v,hv⟩ := Chronological.before g
  have same := (FragWord.Word.same_cut m.ind (hu.symm.trans hv) ((size_eq ..).mp eq)).1
  cases same
  exact .inr (.inr ⟨rfl,Slots.line_eq f g⟩)

variable {U V : Rows m}

omit [View] in
theorem fits_mono {j : Nat} (h : k ≤ j) (f : Fits p k U) : Fits p j U :=
  fun {_ _} s {_} hv => m.h.discrete.trans (f s hv) (m.h.discrete.mul_mono _ ((m.R.le ..).mpr h))

private def Piece (k : Nat) (r a : m.R.Word) (U V : Rows m) (i j : m.D) (w : m.R.Word) :=
  (i = offset (k+k) r ∧ j = middle k r a ∧ U r a w) ∨
  (i = middle k r a ∧ j = offset (k+k) (m.stream.push r a) ∧ V r a w)

private theorem within {i j : m.D} {w : m.R.Word} (h : Piece k r a U V i j w) :
    m.O.le (offset (k+k) r) i ∧ m.O.le j (offset (k+k) (m.stream.push r a)) := by
  rcases h with ⟨rfl,rfl,_⟩|⟨rfl,rfl,_⟩
  · rw [next_offset]; exact ⟨m.h.discrete.refl _,le_add m.h _ _⟩
  exact ⟨le_add m.h _ _,m.h.discrete.refl _⟩

theorem tape_layout (u : Fits p k U) (v : Fits p k V) (uu : Unique p U) (uv : Unique p V) :
    Layout m (offset (k+k) p) (tape p k U V) := by
  constructor
  · rintro i j w ⟨r,a,f,⟨rfl,rfl,x⟩|⟨rfl,rfl,x⟩⟩
    · exact add_l m.h _ (u f x)
    rw [next_offset]
    exact add_l m.h _ (v f x)
  · rintro i j w ⟨r,a,f,x⟩
    refine m.h.discrete.trans (within (k := k) (r := r) (a := a) (U := U) (V := V) (w := w) x).2 ?_
    exact mul_l m.h _ ((size_le ..).mpr (Pref.le f.2.2))
  · rintro i j w s t y ⟨r,a,f,x⟩ ⟨q,b,g,z⟩
    have X := within (k := k) (r := r) (a := a) (U := U) (V := V) (w := w) x
    have Z := within (k := k) (r := q) (a := b) (U := U) (V := V) (w := y) z
    rcases line_order f g with e|e|⟨rfl,rfl⟩
    · exact .inl (m.h.discrete.trans X.2 (m.h.discrete.trans (mul_l m.h _ e) Z.1))
    · exact .inr (.inl (m.h.discrete.trans Z.2 (m.h.discrete.trans (mul_l m.h _ e) X.1)))
    rcases x with ⟨rfl,rfl,x⟩|⟨rfl,rfl,x⟩ <;> rcases z with ⟨rfl,rfl,z⟩|⟨rfl,rfl,z⟩
    · exact .inr (.inr ⟨rfl,rfl,uu f x z⟩)
    · exact .inl (m.h.discrete.refl _)
    · exact .inr (.inl (m.h.discrete.refl _))
    exact .inr (.inr ⟨rfl,rfl,uv f x z⟩)

end
end SIT.Sharp.Recast.Padded

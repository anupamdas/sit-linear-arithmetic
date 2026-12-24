import SIT.SharpIntervals
import SIT.SharpGuardWord

/-!
# Literal occurrences in a level-zero model

A node carries the actual prefix to the left of its first symbol. An
occurrence in a guard covers just that printed interval. No count of
positions and no induction over descendants is used in the pass test.
-/
namespace SIT.Sharp.Syntax
open Grammar Words
noncomputable section
variable {m : World} {T : Tallies} {L : Fm}
    {w a b p x y g d u v : m.R.Word}

def header (x : m.R.Word) := m.R.word [.all] ⋄ x ⋄ m.R.word [.imp]

def binder (T : Tallies) (L : Fm) (w x g d : m.R.Word) : Prop :=
  w = m.R.word [.all] ⋄ x ⋄ m.R.word [.imp] ⋄ g ⋄ d ∧
    x.isName ∧ T.form m g ∧ Guard L x g ∧ T.form m d

theorem binder.unique (h : binder T L w x g d) (k : binder T L w y u v) :
    x = y ∧ g = u ∧ d = v := by
  have t := m.stream.leftCancel (h.1.symm.trans k.1)
  obtain ⟨rfl,hc⟩ := FragWord.Word.name_prefix m.ind h.2.1 k.2.1 t
  exact ⟨rfl,h.2.2.1.prefix k.2.2.1 (m.stream.leftCancel hc)⟩

theorem binder.form (h : binder T L w x g d) : T.form m w := by
  rw [h.1]
  exact T.form_all h.2.1 (T.form_imp h.2.2.1 h.2.2.2.2)

def starts (t : Tok) (w : m.R.Word) := ∃ u, w = m.R.word [t] ⋄ u

def bad (T : Tallies) (L : Fm) (w : m.R.Word) : Prop :=
  starts .bd w ∨ (starts .all w ∧ ¬∃ x g d, binder T L w x g d)

structure Node (T : Tallies) (m : World) where
  start : m.R.Word
  val : m.R.Word
  form : T.form m val

theorem Node.ext {i j : Node T m} (s : i.start = j.start) (v : i.val = j.val) : i = j := by
  cases i; cases j
  congr

def part (i j : Node T m) : Prop :=
  ∃ l r, j.val = l ⋄ i.val ⋄ r ∧ i.start = j.start ⋄ l

def skip (L : Fm) (j k : Node T m) : Prop :=
  ∃ x d, binder T L j.val x k.val d ∧ k.start = j.start ⋄ header x

def intervals (T : Tallies) (L : Fm) (m : World) : Intervals (Node T m) where
  part := part
  bad i := bad T L i.val
  skip := skip L
  self i := ⟨m.stream.empty,m.stream.empty,by rw [leftId,rightId],by rw [rightId]⟩
  trans := by
    rintro i j k ⟨l,r,h,s⟩ ⟨u,v,t,e⟩
    exact ⟨u ⋄ l,r ⋄ v,by simp only [t,h,assoc],by rw [s,e,assoc]⟩
  proper := by
    rintro j k ⟨x,d,h,s⟩
    refine ⟨⟨header x,d,by simp only [header,h.1,assoc],s⟩,?_⟩
    rintro ⟨l,r,_,t⟩
    rw [s,assoc] at t
    have q := m.stream.leftCancel ((rightId _).trans t)
    exact One.ne (a := m.R.word [.all]) rfl (m.stream.unit (m.stream.unit q.symm).1).1
  unique := by
    rintro j k i ⟨x,d,h,s⟩ ⟨y,u,f,e⟩
    obtain ⟨rfl,g,_⟩ := h.unique f
    exact Node.ext (s.trans e.symm) g

/-- A fixed number of nested cuts finds the binder, its guard and the
particular occurrence within that guard. -/
def covers (T : Tallies) (L : Fm) (w l a : m.R.Word) : Prop :=
  ∃ p b q, w = p ⋄ b ⋄ q ∧ ∃ x g d, binder T L b x g d ∧
    ∃ u v, g = u ⋄ a ⋄ v ∧ l = p ⋄ header x ⋄ u

def pass (T : Tallies) (L : Fm) (w : m.R.Word) : Prop :=
  ∀ l a r, w = l ⋄ a ⋄ r → T.form m a → bad T L a → covers T L w l a

theorem pass_iff (L : Fm) (p : m.R.Word) (hw : T.form m w) :
    pass T L w ↔ (intervals T L m).pass ⟨p,w,hw⟩ := by
  constructor
  · rintro f i ⟨l,r,h,s⟩ t
    obtain ⟨z,b,q,e,x,g,d,k,u,v,hg,hl⟩ := f l i.val r h i.form t
    refine ⟨⟨p ⋄ z,b,k.form⟩,⟨(p ⋄ z) ⋄ header x,g,k.2.2.1⟩,
      ⟨z,q,e,rfl⟩,⟨x,d,k,rfl⟩,u,v,hg,?_⟩
    change i.start = ((p ⋄ z) ⋄ header x) ⋄ u
    exact s.trans (by simp only [hl,assoc])
  · intro h l a r e ha t
    obtain ⟨j,k,⟨z,q,hj,s⟩,⟨x,d,f,o⟩,⟨u,v,hg,hl⟩⟩ :=
      h ⟨p ⋄ l,a,ha⟩ ⟨l,r,e,rfl⟩ t
    refine ⟨z,j.val,q,hj,x,k.val,d,f,u,v,hg,?_⟩
    change p ⋄ l = k.start ⋄ u at hl
    change j.start = p ⋄ z at s
    rw [o,s,assoc,assoc] at hl
    exact m.stream.leftCancel hl

end
end SIT.Sharp.Syntax

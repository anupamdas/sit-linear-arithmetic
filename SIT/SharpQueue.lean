import SIT.SharpFields
import SIT.SharpCapacity
import SIT.SharpSplit

/-!
# The first pass as a sorted queue of literal keys

Keys are represented by a slot start and token length. The extra cell
at the end of each slot pays for its delimiter. All quantifiers in the
instructions range up to |z|. The prior tape W is read only before s.
-/
namespace SIT.Sharp.Queue
open FragBuss FragDef Semantics
variable {D : Type} {R : Ops D}
abbrev Test (D : Type) := D → D → Prop
abbrev Letters (D : Type) := D → D → D → Prop
variable {z sep n s t i a j b k p q d : D} {W K : Test D} {L : Letters D}

structure Source (R : Ops D) (z sep n : D) (K : Test D) (L : Letters D) : Prop where
  small : ∀ {i a}, K i a → R.le i (R.len z) ∧ R.le a (R.len z)
  room : ∀ {i a j}, K i a → R.le j a → ¬R.le n (R.add i j)
  disjoint : ∀ {i a j b k d}, K i a → K j b → R.le k a → R.le d b →
    R.add i k = R.add j d → i=j ∧ a=b ∧ k=d
  token : ∀ {i a j}, K i a → ¬R.le a j → ∃ d, R.le d (R.len z) ∧ L i j d ∧ d ≠ sep
  single : ∀ {i a j d e}, K i a → ¬R.le a j → L i j d → L i j e → d=e
  literal : ∀ {i j a}, K i a → K j a →
    (∀ k, ¬R.le a k → ∃ d, L i k d ∧ L j k d) → i=j

def Start (R : Ops D) (z sep : D) (W : Test D) (s p : D) :=
  R.le p s ∧ (p = R.zero ∨ ∃ q, R.le q (R.len z) ∧ R.succ q=p ∧ W q sep) ∧
    ∀ q, R.le q (R.len z) → R.le p q → ¬R.le s q → ¬ W q sep

def Copy (R : Ops D) (z : D) (L : Letters D) (W : Test D) (i p k : D) :=
  ∀ j, R.le j (R.len z) → ¬ R.le k j →
    ∃ d, R.le d (R.len z) ∧ L i j d ∧ W (R.add p j) d

def Record (R : Ops D) (z sep : D) (L : Letters D) (W : Test D) (i a p q : D) :=
  Start R z sep W q p ∧ W q sep ∧ R.add p a=q ∧ Copy R z L W i p a

def Done (R : Ops D) (z sep : D) (L : Letters D) (W : Test D) (s i a : D) :=
  ∃ p, R.le p (R.len z) ∧ ∃ q, R.le q (R.len z) ∧ ¬ R.le s q ∧ Record R z sep L W i a p q

def Pending (R : Ops D) (z sep : D) (K : Test D) (L : Letters D) (W : Test D) (s i a : D) :=
  K i a ∧ ¬Done R z sep L W s i a

def First (R : Ops D) (z sep : D) (K : Test D) (L : Letters D) (W : Test D) (s i a : D) :=
  Pending R z sep K L W s i a ∧
    ∀ j, R.le j (R.len z) → ∀ b, R.le b (R.len z) → Pending R z sep K L W s j b →
      R.le a b ∧ (b=a → R.le i j)

def Cursor (R : Ops D) (z sep : D) (W : Test D) (s p k : D) :=
  Start R z sep W s p ∧ R.add p k=s

def Progress (R : Ops D) (z sep : D) (K : Test D) (L : Letters D) (W : Test D) (s : D) :=
  ∀ i, R.le i (R.len z) → ∀ a, R.le a (R.len z) → First R z sep K L W s i a →
    ∃ p, R.le p (R.len z) ∧ ∃ k, R.le k (R.len z) ∧ Cursor R z sep W s p k ∧ R.le k a ∧
      Copy R z L W i p k

def Visit (R : Ops D) (z sep : D) (K : Test D) (L : Letters D) (W : Test D) (s i a k : D) :=
  First R z sep K L W s i a ∧ ∃ p, R.le p (R.len z) ∧ Cursor R z sep W s p k

def Issue (R : Ops D) (z sep : D) (K : Test D) (L : Letters D) (W : Test D) (s d : D) :=
  ∃ i, R.le i (R.len z) ∧ ∃ a, R.le a (R.len z) ∧ ∃ k, R.le k (R.len z) ∧
    Visit R z sep K L W s i a k ∧ ((k=a ∧ d=sep) ∨ (¬R.le a k ∧ L i k d))

def Charge (R : Ops D) (z sep : D) (K : Test D) (L : Letters D) (W : Test D) (s y : D) :=
  ∃ i, R.le i (R.len z) ∧ ∃ a, R.le a (R.len z) ∧ ∃ k, R.le k (R.len z) ∧
    Visit R z sep K L W s i a k ∧ R.le k a ∧ R.add i k=y

structure Printed (R : Ops D) (z sep n : D) (K : Test D) (L : Letters D) (W : Test D) : Prop where
  unique : ∀ {s d e}, ¬ R.le n s → W s d → W s e → d=e
  issued : ∀ {s d}, ¬ R.le n s → Issue R z sep K L W s d → W s d
  delimiter : ∀ {s}, ¬ R.le n s → W s sep → Issue R z sep K L W s sep

variable (H : R.Models 0)
include H

theorem Start.before (f : Start R z sep W s p) (g : Start R z sep W t q)
    (_le : R.le s t) (h : R.le q s) : R.le q p := by
  apply Classical.byContradiction
  intro l
  rcases g.2.1 with e|⟨v,vz,rfl,w⟩
  · exact l (e ▸ H.discrete.least _)
  exact f.2.2 v vz (le_not_succ H l) (succ_not_le H h) w

theorem Start.unique (f : Start R z sep W s p) (g : Start R z sep W s q) : p=q :=
  H.discrete.antisymm (g.before H f (H.discrete.refl _) f.1) (f.before H g (H.discrete.refl _) g.1)

theorem Cursor.unique (f : Cursor R z sep W s p i) (g : Cursor R z sep W s q j) : i=j := by
  have e := f.2.trans g.2.symm
  rw [f.1.unique H g.1,H.discrete.add_comm q i,H.discrete.add_comm q j] at e
  exact H.discrete.add_cancel e

theorem First.unique (h : Source R z sep n K L)
    (f : First R z sep K L W s i a) (g : First R z sep K L W s j b) : i=j ∧ a=b := by
  have e := f.2 j (h.small g.1.1).1 b (h.small g.1.1).2 g.1
  have d := g.2 i (h.small f.1.1).1 a (h.small f.1.1).2 f.1
  have k := H.discrete.antisymm e.1 d.1
  exact ⟨H.discrete.antisymm (e.2 k.symm) (d.2 k),k⟩

theorem Visit.unique (h : Source R z sep n K L)
    (f : Visit R z sep K L W s i a k) (g : Visit R z sep K L W s j b d) : i=j ∧ a=b ∧ k=d := by
  obtain ⟨u,v⟩ := f.1.unique H h g.1
  obtain ⟨_,_,l⟩ := f.2
  obtain ⟨_,_,r⟩ := g.2
  exact ⟨u,v,l.unique H r⟩

theorem Issue.unique {e : D} (h : Source R z sep n K L)
    (f : Issue R z sep K L W s i) (g : Issue R z sep K L W s e) : i=e := by
  obtain ⟨j,_,b,_,d,_,u,f⟩ := f
  obtain ⟨j',_,b',_,d',_,v,g⟩ := g
  obtain ⟨rfl,rfl,rfl⟩ := u.unique H h v
  rcases f with ⟨rfl,rfl⟩|⟨l,x⟩ <;> rcases g with ⟨w,rfl⟩|⟨k,y⟩
  · rfl
  · exact absurd (H.discrete.refl _) k
  · exact l.elim (w ▸ H.discrete.refl _)
  · exact h.single u.1.1.1 l x y

theorem Done.mono (f : Done R z sep L W s i a) (le : R.le s t) : Done R z sep L W t i a := by
  obtain ⟨p,hp,q,hq,l,e⟩ := f
  exact ⟨p,hp,q,hq,fun u => l (H.discrete.trans le u),e⟩

theorem Done.stable (l : R.le s t)
    (gap : ∀ q, R.le q (R.len z) → R.le s q → ¬ R.le t q → ¬W q sep) :
    Done R z sep L W t i a ↔ Done R z sep L W s i a := by
  refine ⟨?_,fun f => f.mono H l⟩
  rintro ⟨p,hp,q,hq,lt,e⟩
  exact ⟨p,hp,q,hq,fun u => gap q hq u lt e.2.1,e⟩

theorem First.stable (l : R.le s t)
    (gap : ∀ q, R.le q (R.len z) → R.le s q → ¬ R.le t q → ¬W q sep) :
    First R z sep K L W t i a ↔ First R z sep K L W s i a := by
  have e (i a) : Pending R z sep K L W t i a ↔ Pending R z sep K L W s i a :=
    and_congr Iff.rfl (not_congr (Done.stable H l gap))
  simp only [First,e]

end SIT.Sharp.Queue

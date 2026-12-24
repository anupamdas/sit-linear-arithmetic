import SIT.SharpPadded
import SIT.SharpSlotLetters
import SIT.SharpCountedForm

/-!
# Compiling an indexed family of bounded rows into one ordinary word

Reserve a common width. A row is a word followed by unused cells. The
word is provided through a sharp reader, never quantified in the object
language. Compact the cells before checking the running invariant.
-/
namespace SIT.Sharp.GridTape
open FragDef Semantics
variable {m : World} {Γ Δ : Ctx m.D} {σ : Val m.D} {x : Γ.X}
  {z n w s i j k d : m.D} {v u p q : m.R.Word} {T A : m.D → m.R.Word → Prop}

def Reader (m : World) (Γ : Ctx m.D) (T : m.D → m.R.Word → Prop) :=
  ∀ {Δ : Ctx m.D} {f : Δ.X → Γ.X}, Ext Δ Γ f → ∀ {i : Fn Δ}, Num m.O Δ i →
    ∀ {F : Δ.X → m.R.Word → Prop},
      (∀ {Θ : Ctx m.D} {g : Θ.X → Δ.X}, Ext Θ Δ g → ∀ {V : WFn m.h Θ},
        WordDef m Θ V → Pred m.O Θ (fun y => F (g y) (V y))) →
      Pred m.O Δ (fun y => ∃ v, T (i y) v ∧ F y v)

def Invariant (m : World) (Γ : Ctx m.D) (A : m.D → m.R.Word → Prop) :=
  ∀ {Δ : Ctx m.D} {f : Δ.X → Γ.X}, Ext Δ Γ f → ∀ {i : Fn Δ} {V : WFn m.h Δ},
    Num m.O Δ i → Counted m Δ V → Pred m.O Δ (fun y => A (i y) (V y))

structure Plan (m : World) (n w : m.D) (T : m.D → m.R.Word → Prop) : Prop where
  total : ∀ s, m.R.LT s n → ∃ v, T s v
  single : ∀ {s u v}, m.R.LT s n → T s u → T s v → u=v
  fits : ∀ {s v}, m.R.LT s n → T s v → m.O.le (m.h.size v) w

def Keep (m : World) (z n w : m.D) (T : m.D → m.R.Word → Prop) (k : m.D) :=
  ∃ s, m.O.le s (m.O.len z) ∧ m.R.LT s n ∧
    ∃ j, m.O.le j (m.O.len z) ∧ m.O.add (m.O.mul s w) j = k ∧
      ∃ v, T s v ∧ m.R.LT j (m.h.size v)

def Tok (m : World) (z n w : m.D) (T : m.D → m.R.Word → Prop) (k d : m.D) :=
  ∃ s, m.O.le s (m.O.len z) ∧ m.R.LT s n ∧
    ∃ j, m.O.le j (m.O.len z) ∧ m.O.add (m.O.mul s w) j = k ∧
      ∃ v, T s v ∧ m.R.LT j (m.h.size v) ∧ Digit m v.raw j d

variable (hz : Num m.O Γ (fun _ => z)) (hn : Num m.O Γ (fun _ => n))
  (hw : Num m.O Γ (fun _ => w)) (rt : Reader m Γ T)
include hz hn hw rt

theorem Keep.defn : TestDef m.O Γ (fun _ => Keep m z n w T) := by
  intro Δ f e k hk
  unfold Keep
  apply (hz.lift e).sharpEx
  intro Θ g a s hs
  have u := e.comp a
  apply ((hn.lift u).leS hs).neg.and
  apply (hz.lift u).sharpEx
  intro Λ t b j hj
  have l := u.comp b
  apply ((((hs.lift b).mul (hw.lift l)).add hj).eqS (hk.lift (a.comp b))).and
  exact rt l (hs.lift b) (F:=fun y v => m.R.LT (j y) (m.h.size v))
    (fun {_ _} r {_} h => (h.size.leS (hj.lift r)).neg)

theorem Tok.defn : RuleDef m.O Γ (fun _ => Tok m z n w T) := by
  intro Δ f e k d hk hd
  unfold Tok
  apply (hz.lift e).sharpEx
  intro Θ g a s hs
  have u := e.comp a
  apply ((hn.lift u).leS hs).neg.and
  apply (hz.lift u).sharpEx
  intro Λ t b j hj
  have l := u.comp b
  apply ((((hs.lift b).mul (hw.lift l)).add hj).eqS (hk.lift (a.comp b))).and
  apply rt l (hs.lift b) (F:=fun y v => m.R.LT (j y) (m.h.size v) ∧
    Digit m v.raw (j y) (d (g (t y))))
  intro Ψ _ r _ h
  exact ((h.size.leS (hj.lift r)).neg).and (h.digit (hj.lift r) (hd.lift ((a.comp b).comp r)))

omit hz hn hw rt
variable (p0 : Plan m n w T)
include p0

theorem Plan.digits (z : m.D) : Digits m (m.O.mul n w) (Keep m z n w T) (Tok m z n w T) := by
  rintro k _ ⟨s,hs,ln,j,hj,rfl,v,hv,lt⟩
  obtain ⟨d,h,ld⟩ := digit_exists m v.raw j
  refine ⟨d,ld,⟨s,hs,ln,j,hj,rfl,v,hv,lt,h⟩,?_⟩
  rintro e _ ⟨i,_,li,u,_,eq,x,hx,lx,he⟩
  obtain ⟨rfl,rfl⟩ := Packed.address m.h
    (m.R.lt_of_lt_of_le lx (p0.fits li hx)) (m.R.lt_of_lt_of_le lt (p0.fits ln hv)) eq
  obtain rfl := p0.single li hx hv
  exact he.unique h

theorem Plan.read {C : m.D → m.D → Prop} (cap : m.O.le (m.O.mul n w) (m.O.len z))
    (small : m.O.le n (m.O.len z))
    (comp : Compacted m (m.O.mul n w) (Keep m z n w T) (Tok m z n w T) C q)
    (hs : m.R.LT s n) (hv : T s v) (start : C (m.O.mul s w) i) :
    Slice q i v ∧ C (m.O.mul (m.O.succ s) w) (m.O.add i (m.h.size v)) := by
  have room := p0.fits hs hv
  have last := m.h.discrete.mul_mono w (m.h.discrete.discrete hs)
  have sc := m.R.trans (m.R.le_of_lt hs) small
  have wc : m.O.le w (m.O.len z) := by
    have a := m.h.discrete.mul_mono w (m.h.discrete.trans
      (m.h.discrete.one_le (m.h.discrete.succ_ne_zero s)) (m.h.discrete.discrete hs))
    rw [m.h.discrete.mul_comm m.O.one,m.h.discrete.mul_one] at a
    exact m.h.discrete.trans a cap
  refine comp.slot start ?_ last ?_ ?_ ?_
  · rw [succ_mul m.h]
    exact add_l m.h _ room
  · intro j lt
    exact ⟨s,sc,hs,j,m.R.trans (m.R.le_of_lt lt) (m.R.trans room wc),rfl,v,hv,lt⟩
  · intro j d lt h
    exact ⟨s,sc,hs,j,m.R.trans (m.R.le_of_lt lt) (m.R.trans room wc),rfl,v,hv,lt,h⟩
  · rintro k lo hi ⟨t,_,ht,j,_,e,u,hu,lt⟩
    have le : m.O.le (m.O.mul s w) k := m.h.discrete.trans (le_add m.h _ _) lo
    have l := m.R.lt_of_lt_of_le lt (p0.fits ht hu)
    have low : m.O.le (m.O.mul t w) k := (m.h.discrete.le_iff ..).mpr ⟨_,e⟩
    have top : ¬m.O.le (m.O.mul (m.O.succ t) w) k := by
      rw [succ_mul m.h,← e]
      exact fun h => l ((LocalCount.left_add_le m.h ..).mpr h)
    have eq := m.h.discrete.antisymm (div_mono m.h le top (m.h.discrete.refl _))
      (div_mono m.h low hi (m.h.discrete.refl _))
    subst t
    obtain rfl := p0.single hs hu hv
    rw [← e] at lo
    exact lt ((LocalCount.left_add_le m.h ..).mpr lo)

end SIT.Sharp.GridTape

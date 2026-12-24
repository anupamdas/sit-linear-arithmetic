import SIT.SharpNames

/-! # Digit emission and slice recognition for an entire name description

Both tests are sharp even if the generated word itself is large. The
word appears in the correctness theorem, never as a quantified variable
of the test on the output tape.
-/
namespace SIT.Sharp.Names.Layout
open FragBuss FragDef Semantics Words
noncomputable section
variable {m : World} {z b r i j k d a n : m.D} {x w : m.R.Word} {L : Layout}
  {Γ : Ctx m.D} {Z B P I A : Fn Γ} {X : WFn m.h Γ}

def Emit (L : Layout) (m : World) (z b r i k d : m.D) :=
  m.R.LT d (m.R.emb 16) ∧
    ∀ j, m.O.le j (m.O.len (m.R.emb 16)) → m.R.LT j (m.R.emb 4) →
      (L.Read m z b r i (m.R.addFn (offset m k) j) ↔ Bit m.O d j)

theorem Emit.defn (L : Layout) (m : World) : Def6 m.O (L.Emit m) := by
  intro Γ z b r i k d hz hb hr hi hk hd
  have s := Num.emb m.h Γ 16
  unfold Emit
  apply (s.leS hd).neg.and
  apply s.sharpAll
  intro Δ t e j hj
  have f := Num.emb m.h Δ 4
  have off := Num.radd m.h (Num.rmul m.h (hk.lift e) f) hj
  exact (f.leS hj).neg.imp ((Read.defn L m (hz.lift e) (hb.lift e)
    (hr.lift e) (hi.lift e) off).iff (Bit.definable (hd.lift e) hj))

theorem Prints.emit (h : L.Prints m z b r i w) (hk : m.R.LT k (m.h.size w)) :
    L.Emit m z b r i k d ↔ Digit m w.raw k d := by
  rw [digit_bits]
  refine and_congr_right (fun _ => ?_)
  constructor
  · intro e j hj
    have len : m.O.le j (m.O.len (m.R.emb 16)) := by
      change m.M.le _ (m.h.lenOps.len (m.R.emb 16))
      rw [(jump16 m.h).2]
      exact m.R.trans (m.R.le_of_lt hj) (m.R.le_add_right ..)
    exact (h.2 _ (digit_pos hk hj)).trans (e j len hj)
  · exact fun e j _ hj => (h.2 _ (digit_pos hk hj)).symm.trans (e j hj)

def Hit (L : Layout) (m : World) (z b r i : m.D) (x : m.R.Word) (a : m.D) :=
  ∃ n, m.O.le n (m.O.len x.code) ∧ L.ShortSize m z b r i n ∧
    m.O.le (m.R.addFn a n) (m.h.size x) ∧
    ∀ t, m.O.le t (m.O.len x.code) → m.R.LT t (offset m n) →
      (Bit m.O x.raw (m.R.addFn (offset m a) t) ↔ L.Read m z b r i t)

theorem Hit.defn (L : Layout) (hz : Num m.O Γ Z) (hb : Num m.O Γ B)
    (hr : Num m.O Γ P) (hi : Num m.O Γ I) (hx : WNum m.h Γ X) (ha : Num m.O Γ A) :
    Pred m.O Γ (fun y => L.Hit m (Z y) (B y) (P y) (I y) (X y) (A y)) := by
  unfold Hit
  apply hx.code.sharpEx
  intro Δ s e n hn
  apply (ShortSize.defn L m (hz.lift e) (hb.lift e) (hr.lift e) (hi.lift e) hn).and
  apply ((Num.radd m.h (ha.lift e) hn).leS (hx.size.lift e)).and
  apply (hx.code.lift e).sharpAll
  intro Θ q f t ht
  have g := e.comp f
  have s := Num.emb m.h Θ 4
  have index := Num.radd m.h (Num.rmul m.h (ha.lift g) s) ht
  exact ((Num.rmul m.h (hn.lift f) s).leS ht).neg.imp
    ((Bit.definable (hx.raw.lift g) index).iff
      (Read.defn L m (hz.lift g) (hb.lift g) (hr.lift g) (hi.lift g) ht))

variable (g : Budget.Block m.h (m.O.len z) b r)
include g

theorem Prints.size (le : m.O.le (m.O.len i) b) (h : L.Prints m z b r i w) :
    L.ShortSize m z b r i n ↔ m.h.size w = n := by
  constructor
  · rintro ⟨u,_,hu,v,_,hv,rfl⟩
    exact h.1.unique g le ⟨_,⟨u,hu,v,hv,rfl⟩,rfl⟩
  · rintro rfl
    exact ((Check.iff g le).mpr h).1

theorem Prints.hit (le : m.O.le (m.O.len i) b) (h : L.Prints m z b r i w) :
    L.Hit m z b r i x a ↔ Slice x a w := by
  constructor
  · rintro ⟨n,_,hn,bound,p⟩
    obtain rfl := (h.size g le).mp hn
    obtain ⟨y,hy,ey⟩ := slice_exists bound
    have eq : w = y := by
      apply word_ext ey.symm
      intro j hj
      have len : m.O.le (offset m (m.h.size w)) (m.O.len x.code) := by
        change m.M.le _ (m.h.lenOps.len _)
        rw [(size_jump x).code_len x]
        exact m.R.trans (m.R.mul_le_mul_right _ (m.R.trans (m.R.le_add_left ..) bound))
          (m.R.le_add_right ..)
      exact (h.2 _ hj).trans ((p _ (m.R.trans (m.R.le_of_lt hj) len) hj).symm.trans
        (hy.bits (by rw [ey]; exact hj)))
    exact eq.symm ▸ hy
  · intro t
    have len := m.R.trans (m.R.trans (m.R.le_add_left ..) t.bound) (size_bound x)
    exact ⟨_,len,(h.size g le).mpr rfl,t.bound,fun j _ hj => (t.bits hj).trans (h.2 j hj)⟩

end
end SIT.Sharp.Names.Layout

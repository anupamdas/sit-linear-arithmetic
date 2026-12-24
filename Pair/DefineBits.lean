import Pair.Unary

/-!
# Uniform bounded formulas for the literal halving tape tests

Every combinator below starts from arithmetic term and formula syntax,
independently of the existence and correctness of a halving tape.
-/
namespace Rank.PairScan.Define
open SIT SIT.Sharp.Uniform Rank.Engine
noncomputable section
open Classical
variable {Γ : Ctx} {n i j u v r : Fn Γ}

theorem two (Γ : Ctx) : Num Γ (fun m _ => (2 : (ofSharp m).X)) := by
  apply (Num.emb Γ 2).congr
  intro m _
  exact (Rank.Print.emb (m := ofSharp m) m.h 2).trans Nat.cast_ofNat

theorem four (Γ : Ctx) : Num Γ (fun m _ => (4 : (ofSharp m).X)) := by
  apply (Num.emb Γ 4).congr
  intro m _
  exact (Rank.Print.emb (m := ofSharp m) m.h 4).trans Nat.cast_ofNat

theorem double (hn : Num Γ n) : Num Γ (fun m a => m.O.mul (2 : (ofSharp m).X) (n m a)) :=
  (two Γ).mul hn

theorem eachLt (hn : Num Γ n) {F : ∀ m, Γ.X m → m.D → Prop}
    (d : ∀ {Δ : Ctx} {s : Proj Δ Γ}, Ext Δ Γ s → ∀ {v : Fn Δ},
      Num Δ v → Pred Δ (fun m a => F m (s m a) (v m a))) :
    Pred Γ (fun m a => ∀ j : (ofSharp m).X, j < n m a → F m a j) := by
  apply (hn.each (F := fun m a j => m.R.LT j (n m a) → F m a j)
    (fun {_ _} e {_} hj => (hj.lt (hn.lift e)).imp (d e hj))).congr
  intro m a
  exact ⟨fun h j l => h j l.le l,fun h j _ => h j⟩

theorem high (hn : Num Γ n) (hu : Num Γ u) (hi : Num Γ i) (hj : Num Γ j) :
    Pred Γ (fun m a => Rank.PairScan.hi (m := ofSharp m) (n m a) (u m a) (i m a) (j m a)) := by
  unfold Rank.PairScan.hi
  apply (double hn).bind
  intro Δ s e k hk
  exact (((hk.add (hj.lift e)).succ).eq ((double (hn.msp hi)).lift e)).and
    ((hu.lift e).bit (double hk))

theorem low (hn : Num Γ n) (hu : Num Γ u) (hi : Num Γ i) (hj : Num Γ j) :
    Pred Γ (fun m a => carry (m := ofSharp m) (n m a) (u m a) (i m a) (j m a)) := by
  unfold carry
  apply ((Num.zero Γ).lt hj).and
  apply (double hn).bind
  intro Δ s e k hk
  exact ((hk.add (hj.lift e)).eq ((double (hn.msp hi)).lift e)).and
    ((hu.lift e).bit (double hk).succ)

theorem odd (hn : Num Γ n) (hu : Num Γ u) (hi : Num Γ i) :
    Pred Γ (fun m a => extra (m := ofSharp m) (n m a) (u m a) (i m a)) :=
  ((double (hn.msp hi.succ)).lt (hn.msp hi)).and
    (high hn hu hi (double (hn.msp hi.succ)))

theorem marked (hn : Num Γ n) (hv : Num Γ v) (hi : Num Γ i) (hj : Num Γ j) :
    Pred Γ (fun m a => mark (m := ofSharp m) (n m a) (v m a) (i m a) (j m a)) := by
  unfold mark
  apply (double hn).bind
  intro Δ s e k hk
  exact (((hk.add (hj.lift e)).succ).eq ((double (hn.msp hi)).lift e)).and
    ((hv.lift e).bit hk)

theorem unary (hn : Num Γ n) (hv : Num Γ v) (hi : Num Γ i) (hr : Num Γ r) :
    Pred Γ (fun m a => field (m := ofSharp m) (n m a) (v m a) (i m a) (r m a)) := by
  unfold field
  apply (hr.le (hn.msp hi)).and
  apply eachLt (hn.msp hi)
  intro Δ s e j hj
  exact (marked (hn.lift e) (hv.lift e) (hi.lift e) hj).iff (hj.lt (hr.lift e))

end
end Rank.PairScan.Define

import SIT.SharpNameRows
import SIT.SharpShift
import SIT.SharpReader

/-!
# Sharp counts for the two distinct digit-header sizes

One common auxiliary parameter suffices for all the names in an input.
It only changes the bound on sharp quantifiers. A single local counter
then covers every bit of every unary index. No new tape is requested
inside the definition of a digit offset.
-/
namespace SIT.Sharp.Names
open FragBuss FragDef Semantics
variable {D : Type} {R : Ops D}
variable {z b r i j s c d : D} {bit : Bool}

private theorem spare (H : R.Models 0) (p : D) (c n : Nat) :
    ∃ z, R.le (R.len p) (R.len z) ∧ R.le (H.ring.emb n) (R.len z) ∧
      R.le (H.ring.emb c) (R.len (R.len z)) := by
  let k := 2^c+n+1
  let v := R.succ (R.add p p)
  have vp := H.len_odd p
  have vp1 : R.le R.one (R.len v) := by
    rw [show R.len v = _ from vp,Functional.Ops.succ,H.discrete.add_comm]
    exact le_add H _ _
  have k1 : R.le R.one (H.ring.emb k) := by
    rw [← H.emb_one]
    exact (H.ring.le _ _).mpr (Nat.succ_pos _)
  have vc := capacity H v k
  have t := H.discrete.trans (le_add H _ R.one) vc
  have u := mul_l H (H.ring.emb k) vp1
  rw [H.discrete.mul_one] at u
  have ku := H.discrete.trans u t
  have e := H.discrete.mul_mono (R.len v) k1
  rw [H.discrete.mul_comm R.one,H.discrete.mul_one] at e
  have len : R.le (R.len p) (R.len v) := by
    rw [show R.len v = _ from vp]
    exact le_add H _ _
  have co : R.le (H.ring.emb (2^c)) (H.ring.emb k) :=
    (H.ring.le ..).mpr (Nat.le.step (Nat.le_add_right ..))
  have no : R.le (H.ring.emb n) (H.ring.emb k) :=
    (H.ring.le ..).mpr (Nat.le.step (Nat.le_add_left ..))
  have jump := Budget.standardJump H.ring H.lenOps c
  have le : R.le (H.ring.emb c) (R.len (H.ring.emb (2^c))) := by
    change R.le _ (H.lenOps.len _)
    rw [jump.2]
    exact H.ring.le_add_right _ _
  exact ⟨_,H.discrete.trans len (H.discrete.trans e t),H.discrete.trans no ku,
    H.discrete.trans le (H.len_mono (H.discrete.trans co ku))⟩

theorem reserve (H : R.Models 0) (p : D) (n : Nat) :
    ∃ z b r, Budget.Block H (R.len z) b r ∧ R.le (H.ring.emb n) (R.len z) ∧
      R.le (R.len (R.len p)) b := by
  obtain ⟨u,lo,hn,hi⟩ := spare H p (289*289) n
  have pos : R.le R.one (R.len (R.len u)) := by
    rw [← H.emb_one]
    exact H.discrete.trans ((H.ring.le 1 (289*289)).mpr (by decide)) hi
  have ne : R.len (R.len u) ≠ R.zero := by
    intro e
    rw [e] at pos
    exact H.discrete.one_ne_zero (H.discrete.antisymm pos (H.discrete.least _))
  obtain ⟨a,k,g⟩ := Budget.exists_block H (R.len u) (mt (len_zero_iff H _).mpr ne)
  have bd := g.density
  rw [Budget.sq,H.mul_eq] at bd
  have q := H.discrete.trans bd (H.discrete.mul_mono a hi)
  rw [H.discrete.mul_comm _ a] at q
  exact ⟨u,a,k,g,hn,H.discrete.trans (H.len_mono lo) (H.discrete.mul_reflect ne q)⟩

def IsBit (R : Ops D) (bit : Bool) (i j : D) := if bit then Bit R i j else ¬Bit R i j

theorem IsBit.defn (bit : Bool) : Def2 R (IsBit R bit) := by
  intro Γ a b ha hb
  cases bit
  · exact (Bit.definable ha hb).neg
  · exact Bit.definable ha hb

def Tally (R : Ops D) (bit : Bool) (z b r i : D) :=
  Blocks.Part R z b r (IsBit R bit i) R.zero

theorem Tally.defn (bit : Bool) : Def6 R (Tally R bit) := by
  intro Γ z b r i s c hz hb hr hi hs hc
  exact Blocks.Part.defn (P:=fun x => IsBit R bit (i x)) hz hb hr
    (fun {_ _} e {_} hj => IsBit.defn bit (hi.lift e) hj)
    (show Ext Γ Γ id from ⟨Nat.le_refl _,fun h => h⟩) (Num.zero R Γ) hs hc

theorem Tally.hosted (R : Ops D) (bit : Bool) (z b r i : D) :
    Census.Hosted R (Tally R bit z b r i) := by
  intro Γ σ x hx
  let A := Γ.push
  let B := A.push
  let C := B.push
  let U := C.push
  have hu := Ctx.assign (Ctx.assign (Ctx.assign (Ctx.assign hx z) b) r) i
  have er := C.ext
  have eb := B.ext.comp er
  have ez := A.ext.comp eb
  refine ⟨U,_,_,_,fun y => Tally R bit y.1.1.1.2 y.1.1.2 y.1.2 y.2,
    Γ.ext.comp ez,hu,rfl,?_,rfl⟩
  intro Δ t e s c hs hc
  exact Tally.defn bit ((Num.last R Γ).lift (ez.comp e)) ((Num.last R A).lift (eb.comp e))
    ((Num.last R B).lift (er.comp e)) ((Num.last R C).lift e) hs hc

theorem tally_law (H : R.Models 0) (g : Budget.Block H (R.len z) b r)
    (bit : Bool) (i : D) : PrefixLaw R b (IsBit R bit i) (Tally R bit z b r i) := by
  let Γ := base D
  let A := Γ.push
  let B := A.push
  let C := B.push
  let U := C.push
  have hx : Γ.sat (fun _ => R.zero) () := trivial
  have hu := Ctx.assign (Ctx.assign (Ctx.assign (Ctx.assign hx z) b) r) i
  have er := C.ext
  have eb := B.ext.comp er
  have ez := A.ext.comp eb
  have l := Blocks.Part.law H (P:=fun y : U.X => IsBit R bit y.2)
    ((Num.last R Γ).lift ez) ((Num.last R A).lift eb) ((Num.last R B).lift er)
    (fun {_ _} e {_} hj => IsBit.defn bit ((Num.last R C).lift e) hj) hu g
  have bd {s c : D} (h : Tally R bit z b r i s c) : R.le c s := by
    have a := l.pbound h (H.discrete.least _)
    rwa [H.discrete.zero_add] at a
  obtain ⟨o,ho⟩ := l.total R.zero R.zero
  have eo := l.empty ho
  subst o
  refine ⟨fun s _ => l.total _ s,fun {_ _ _} _ => l.unique,fun {_ _} _ => bd,
    ho,?_⟩
  intro s c d h hc hd
  apply l.step hc hd (H.discrete.least _)
  rwa [H.discrete.zero_add]

theorem Tally.shift (H : R.Models 0) (g : Budget.Block H (R.len z) b r)
    (h : R.le (R.succ s) b) (u : Tally R bit z b r i R.one c)
    (v : Tally R bit z b r (R.half i) s d) :
    Tally R bit z b r i (R.succ s) (R.add c d) := by
  have p := tally_law H g bit i
  have q := tally_law H g bit (R.half i)
  obtain ⟨a,ha⟩ := p.total _ h
  have ls := H.discrete.trans (le_add H _ R.one) h
  have q' : PrefixLaw R s (IsBit R bit (R.half i)) (Tally R bit z b r (R.half i)) :=
    ⟨fun t ht => q.total _ (H.discrete.trans ht ls),
      fun {_ _ _} ht => q.unique (H.discrete.trans ht ls),
      fun {_ _} ht => q.bound (H.discrete.trans ht ls),q.zero,
      fun {_ _ _} ht => q.step (fun bad => ht (H.discrete.trans ls bad))⟩
  have flip (j) (_ : ¬R.le s j) : IsBit R bit i (R.add R.one j) ↔ IsBit R bit (R.half i) j := by
    have e : R.half i = R.msp i R.one := by
      rw [← H.discrete.succ_zero,H.toBasic.msp_succ,H.toBasic.msp_zero]
    rw [e]
    cases bit
    · exact not_congr (bit_msp H _ _ _).symm
    · exact (bit_msp H _ _ _).symm
  rw [Functional.Ops.succ,H.discrete.add_comm] at h ha ⊢
  have e := Census.shift H (Tally.hosted R bit z b r i) (Tally.hosted R bit z b r (R.half i)) p q' u h
    (H.discrete.trans ls g.fits) flip ha v
  exact e ▸ ha

end SIT.Sharp.Names

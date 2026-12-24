import SIT.SharpCarry
import SIT.SharpBits
import SIT.SharpSearch

/-!
# Safe bit recursion without smash

The induction variable is a candidate number of at most L bits, not a
list of stages. A sharp predicate detects when the most significant
discrepancy is an actual zero and a requested one. Safe dependence on
earlier bits suffices to preserve that condition under increment unless
a solution is reached. A separate sharp maximality argument proves
uniqueness.

This is a length-bounded version of the bit recursion argument in
E. Jeřábek, The strength of sharply bounded induction, Lemma 4.2.
-/

namespace SIT.Sharp
open FragBuss FragDef Semantics
variable {D : Type} {R : Ops D} {Γ Δ : Ctx D}
  {r : Δ.X → Γ.X} {σ : Val D} {x : Γ.X}
  {L a i j w v : D} {f : D → D → Prop} {F : Γ.X → D → D → Prop}

/-- Positions are numbered up from the low end. Earlier positions have
strictly greater indices in the allotted L-bit tape. -/
def Causal (R : Ops D) (L : D) (f : D → D → Prop) : Prop :=
  ∀ i w v, ¬ R.le L i →
    (∀ j, ¬ R.le j i → ¬ R.le L j → (Bit R w j ↔ Bit R v j)) →
    (f i w ↔ f i v)

def Solves (R : Ops D) (L : D) (f : D → D → Prop) (w : D) : Prop :=
  R.le (R.len w) L ∧ ∀ i, ¬ R.le L i → (Bit R w i ↔ f i w)

/-- A single sharp bit prescription using parameters from Γ. The
first numerical input is the bit index and the second is the tape. -/
def RuleDef (R : Ops D) (Γ : Ctx D) (F : Γ.X → D → D → Prop) : Prop :=
  ∀ {Δ : Ctx D} {s : Δ.X → Γ.X}, Ext Δ Γ s → ∀ {i w : Fn Δ},
    Num R Δ i → Num R Δ w → Pred R Δ (fun x => F (s x) (i x) (w x))

theorem RuleDef.lift (h : RuleDef R Γ F) (e : Ext Δ Γ r) :
    RuleDef R Δ (fun x => F (r x)) :=
  fun {_ _} e' {_ _} => h (e.comp e')

private def Ahead (R : Ops D) (a L : D) (f : D → D → Prop) (w i : D) : Prop :=
  ∀ j, R.le j (R.len a) → ¬ R.le L j → ¬ R.le j i → (Bit R w j ↔ f j w)

private def Below (R : Ops D) (a L : D) (f : D → D → Prop) (w : D) : Prop :=
  R.le (R.len w) L ∧ ∃ i, R.le i (R.len a) ∧ ¬ R.le L i ∧
    ¬ Bit R w i ∧ f i w ∧ Ahead R a L f w i

section
variable (H : R.Models 0)
include H

private theorem in_bound (len : R.le L (R.len a)) (hi : ¬ R.le L i) :
    R.le i (R.len a) :=
  H.discrete.trans ((H.discrete.total i L).resolve_right hi) len

private theorem preservesHigher (len : R.le L (R.len a)) (hf : Causal R L f)
    (hc : (¬ Bit R w i) ∨ Bit R (R.succ w) i)
    (hx : Ahead R a L f w i) : Ahead R a L f (R.succ w) i := by
  intro j _ hj ji
  have he := hf j (R.succ w) w hj (fun k kj _ =>
    bit_carry_stops H hc (show ¬ R.le k i from fun e =>
      kj (H.discrete.trans e ((H.discrete.total i j).resolve_right ji))))
  exact (bit_carry_stops H hc ji).trans
    ((hx j (in_bound H len hj) hj ji).trans he.symm)

private theorem mismatch_after_increment (len : R.le L (R.len a)) (hf : Causal R L f)
    (hw : Below R a L f w) (hj : ¬ R.le L j)
    (big : Ahead R a L f (R.succ w) j) (bad : ¬ (Bit R (R.succ w) j ↔ f j (R.succ w))) :
    ¬ Bit R (R.succ w) j := by
  obtain ⟨_,i,ia,hi,zero,one,high⟩ := hw
  intro bit
  have above := preservesHigher H len hf (Or.inl zero) high
  have here : f i (R.succ w) :=
    (hf i (R.succ w) w hi (fun _ gt _ => bit_carry_stops H (Or.inl zero) gt)).mpr one
  by_cases ji : R.le j i
  · by_cases ij : R.le i j
    · cases H.discrete.antisymm ji ij
      exact bad (iff_of_true bit here)
    · exact zero ((bit_carry_stops H (Or.inr bit) ij).mp ((big i ia hi ij).mpr here))
  · exact bad (above j (in_bound H len hj) hj ji)

private theorem no_overflow (hw : Below R a L f w) : R.le (R.len (R.succ w)) L := by
  obtain ⟨l,i,_,hi,zero,_⟩ := hw
  exact (msp_cut H).mp ((msp_carry_stops H (Or.inl zero) hi).trans ((msp_cut H).mpr l))

end

private theorem belowDef {a L w : Fn Δ}
    (hf : RuleDef R Γ F) (e : Ext Δ Γ r) (ha : Num R Δ a)
    (hL : Num R Δ L) (hw : Num R Δ w) :
    Pred R Δ (fun x => Below R (a x) (L x) (F (r x)) (w x)) := by
  refine (hw.len.leS hL).and (ha.sharpEx (F := fun x i => ¬ R.le (L x) i ∧
    ¬ Bit R (w x) i ∧ F (r x) i (w x) ∧ Ahead R (a x) (L x) (F (r x)) (w x) i) ?_)
  intro Z s u i hi
  refine (((hL.lift u).leS hi).neg).and ((Bit.definable (hw.lift u) hi).neg.and
    ((hf (e.comp u) hi (hw.lift u)).and ?_))
  refine (ha.lift u).sharpAll (F := fun y j => ¬ R.le (L (s y)) j → ¬ R.le j (i y) →
    (Bit R (w (s y)) j ↔ F (r (s y)) j (w (s y)))) ?_
  intro Θ t v j hj
  exact (((hL.lift (u.comp v)).leS hj).neg).imp (((hj.leS (hi.lift v)).neg).imp
    ((Bit.definable (hw.lift (u.comp v)) hj).iff
      (hf (e.comp (u.comp v)) hj (hw.lift (u.comp v)))))

/-- Checking all the bit equations of a given tape is itself sharp. -/
theorem RuleDef.check (H : R.Models 0) {a L w : Fn Δ} (hf : RuleDef R Γ F) (e : Ext Δ Γ r)
    (ha : Num R Δ a) (hL : Num R Δ L) (hw : Num R Δ w)
    (len : ∀ x, R.le (L x) (R.len (a x))) :
    Pred R Δ (fun x => Solves R (L x) (F (r x)) (w x)) := by
  have p := ha.sharpAll (F := fun x i => ¬ R.le (L x) i →
      (Bit R (w x) i ↔ F (r x) i (w x))) (by
    intro Z s u i hi
    exact ((hL.lift u).leS hi).neg.imp
      ((Bit.definable (hw.lift u) hi).iff (hf (e.comp u) hi (hw.lift u))))
  exact (hw.len.leS hL).and (p.congr (fun x => ⟨fun h i hi =>
    h i (in_bound H (len x) hi) hi,fun h i _ hi => h i hi⟩))

private theorem firstBad (H : R.Models 0) {n : Fn Γ} (hx : Γ.sat σ x)
    (hn : Num R Γ n) (hf : RuleDef R Γ F)
    (len : R.le (n x) (R.len a)) (hw : R.le (R.len w) (n x))
    (bad : ¬ Solves R (n x) (F x) w) :
    ∃ i, R.le i (R.len a) ∧ ¬ R.le (n x) i ∧ ¬ (Bit R w i ↔ F x i w) ∧
      Ahead R a (n x) (F x) w i := by
  let P : Γ.push.X → D → Prop := fun y i =>
    ¬ R.le (n y.1) i ∧ ¬ (Bit R y.2 i ↔ F y.1 i y.2)
  have yes : ∃ i, R.le i (n x) ∧ P (x,w) i := by
    apply Classical.byContradiction
    intro h
    refine bad ⟨hw,fun i hi => Classical.byContradiction fun ne => ?_⟩
    exact h ⟨i,(H.discrete.total _ _).resolve_right hi,hi,ne⟩
  have defP : Pred R Γ.push.push (fun y => P y.1 y.2) := by
    let e := Γ.ext.comp Γ.push.ext
    have hi := Num.last R Γ.push
    have u := (Num.last R Γ).lift Γ.push.ext
    exact ((hn.lift e).leS hi).neg.and ((Bit.definable u hi).iff (hf e hi u)).neg
  obtain ⟨i,_,⟨hi,b⟩,above⟩ :=
    Sharp.greatest H (F := P) (Ctx.assign hx w) defP len yes
  refine ⟨i,in_bound H len hi,hi,b,?_⟩
  intro j _ hj ji
  exact Classical.byContradiction fun ne =>
    above j ((H.discrete.total _ _).resolve_right hj) ji ⟨hj,ne⟩

theorem Solves.unique (H : R.Models 0) (len : R.le L (R.len a))
    (hf : Causal R L f) (hw : Solves R L f w) (hv : Solves R L f v) :
    w = v := by
  let Γ₀ := base D
  have e : Γ₀.sat (fun _ => R.zero) () := trivial
  let Γ₁ := Γ₀.push
  let Γ₂ := Γ₁.push
  let Γ₃ := Γ₂.push
  let P : Γ₃.X → D → Prop := fun y i =>
    ¬ R.le y.1.1.2 i ∧ ¬ (Bit R y.1.2 i ↔ Bit R y.2 i)
  have defP : Pred R Γ₃.push (fun y => P y.1 y.2) := by
    have hi := Num.last R Γ₃
    have hL := (Num.last R Γ₀).lift (Γ₁.ext.comp (Γ₂.ext.comp Γ₃.ext))
    have hy := (Num.last R Γ₁).lift (Γ₂.ext.comp Γ₃.ext)
    have hz := (Num.last R Γ₂).lift Γ₃.ext
    exact (hL.leS hi).neg.and ((Bit.definable hy hi).iff (Bit.definable hz hi)).neg
  apply Classical.byContradiction
  intro ne
  have yes : ∃ i, R.le i L ∧ P ((((),L),w),v) i := by
    apply Classical.byContradiction
    intro g
    apply ne
    apply bit_ext H hw.1 hv.1
    intro i hi
    exact Classical.byContradiction fun b => g ⟨i,(H.discrete.total _ _).resolve_right hi,hi,b⟩
  obtain ⟨i,_,⟨hi,b⟩,high⟩ :=
    Sharp.greatest H (F := P) (Ctx.assign (Ctx.assign (Ctx.assign e L) w) v) defP len yes
  apply b
  refine (hw.2 i hi).trans ((hf i w v hi ?_).trans (hv.2 i hi).symm)
  intro j ji hj
  exact Classical.byContradiction fun bad =>
    high j ((H.discrete.total _ _).resolve_right hj) ji ⟨hj,bad⟩

private theorem bit_exists (H : R.Models 0) {cap n : Fn Γ} (hx : Γ.sat σ x)
    (ha : Num R Γ cap) (hn : Num R Γ n) (hf : RuleDef R Γ F)
    (len : R.le (n x) (R.len (cap x))) (safe : Causal R (n x) (F x)) :
    ∃ w, Solves R (n x) (F x) w := by
  apply Classical.byContradiction
  intro no
  have lower {u : D} (hu : R.le (R.len u) (n x))
      (block : ∀ j, ¬ R.le (n x) j → Ahead R (cap x) (n x) (F x) u j →
          ¬ (Bit R u j ↔ F x j u) → ¬ Bit R u j) :
      Below R (cap x) (n x) (F x) u := by
    obtain ⟨i,ia,hi,b,h⟩ := firstBad H hx hn hf len hu (fun s => no ⟨_,s⟩)
    have b0 := block i hi h b
    have one : F x i u := Classical.byContradiction fun f0 => b (iff_of_false b0 f0)
    exact ⟨hu,i,ia,hi,b0,one,h⟩
  have start : Below R (cap x) (n x) (F x) R.zero :=
    lower (by rw [H.len_zero]; exact H.discrete.least _) (fun i _ _ _ => bit_zero H i)
  have step (u : D) (h : Below R (cap x) (n x) (F x) u) :
      Below R (cap x) (n x) (F x) (R.succ u) :=
    lower (no_overflow H h) (fun _ => mismatch_after_increment H len safe h)
  have all := Sharp.induct H (F := fun y => Below R (cap y) (n y) (F y)) hx
    (belowDef hf Γ.ext (ha.lift Γ.ext) (hn.lift Γ.ext) (Num.last R Γ)) start step
  have long := H.discrete.trans (all (R.succ (R.add (cap x) (cap x)))).1 len
  rw [H.len_odd] at long
  exact H.discrete.succ_gt _ long

/-- Safe recursion in an arbitrary model. The capacity parameter a and
length L can be any model elements with L ≤ |a|, with no definability
hypothesis on their dependence on the other parameters. -/
theorem bitRec (H : R.Models 0) (hx : Γ.sat σ x) (hf : RuleDef R Γ F)
    (len : R.le L (R.len a)) (safe : Causal R L (F x)) :
    ∃ w, Solves R L (F x) w ∧ ∀ v, Solves R L (F x) v → v = w := by
  obtain ⟨w,hw⟩ := bit_exists H (Γ := Γ.push.push) (F := fun y => F y.1.1) (Ctx.assign (Ctx.assign hx a) L)
    ((Num.last R Γ).lift Γ.push.ext) (Num.last R Γ.push)
    (hf.lift (Γ.ext.comp Γ.push.ext)) len safe
  exact ⟨w,hw,fun _ h => h.unique H len safe hw⟩

def TestDef (R : Ops D) (Γ : Ctx D) (G : Γ.X → D → Prop) : Prop :=
  ∀ {Δ : Ctx D} {s : Δ.X → Γ.X}, Ext Δ Γ s → ∀ {i : Fn Δ},
    Num R Δ i → Pred R Δ (fun y => G (s y) (i y))

/-- A string by bit comprehension with fixed parameters. -/
theorem bitComp (H : R.Models 0) {G : Γ.X → D → Prop} (hx : Γ.sat σ x)
    (hg : TestDef R Γ G) (len : R.le L (R.len a)) :
    ∃ w, R.le (R.len w) L ∧ ∀ i, ¬ R.le L i → (Bit R w i ↔ G x i) := by
  have rule : RuleDef R Γ (fun y i _ => G y i) :=
    fun {_ _} e {_ _} hi _ => hg e hi
  obtain ⟨w,hw,_⟩ := bitRec H (F := fun y i _ => G y i) hx rule len (fun _ _ _ _ _ => Iff.rfl)
  exact ⟨w,hw⟩


theorem bitComp0 (H : R.Models 0) {F : D → Prop}
    (hf : Def1 R F) (len : R.le L (R.len a)) :
    ∃ w, R.le (R.len w) L ∧ ∀ i, ¬ R.le L i → (Bit R w i ↔ F i) := by
  let Γ0 := base D
  have h0 : Γ0.sat (fun _ => R.zero) () := trivial
  refine bitComp H (Γ := Γ0) (G := fun y => F ) h0 ?_ len
  intro Δ s _ i hi
  exact hf hi

theorem bitComp1 (H : R.Models 0) {F : D → D → Prop}
    (hf : Def2 R F) (p0 : D) (len : R.le L (R.len a)) :
    ∃ w, R.le (R.len w) L ∧ ∀ i, ¬ R.le L i → (Bit R w i ↔ F p0 i) := by
  let Γ0 := base D
  have h0 : Γ0.sat (fun _ => R.zero) () := trivial
  let Γ1 := Γ0.push
  have h1 := Ctx.assign h0 p0
  refine bitComp H (Γ := Γ1) (G := fun y => F y.2) h1 ?_ len
  intro Δ s e i hi
  exact hf ((Num.last R Γ0).lift e)
    hi

theorem bitComp2 (H : R.Models 0) {F : D → D → D → Prop}
    (hf : Def3 R F) (p0 p1 : D) (len : R.le L (R.len a)) :
    ∃ w, R.le (R.len w) L ∧ ∀ i, ¬ R.le L i → (Bit R w i ↔ F p0 p1 i) := by
  let Γ0 := base D
  have h0 : Γ0.sat (fun _ => R.zero) () := trivial
  let Γ1 := Γ0.push
  have h1 := Ctx.assign h0 p0
  let Γ2 := Γ1.push
  have h2 := Ctx.assign h1 p1
  refine bitComp H (Γ := Γ2) (G := fun y => F y.1.2 y.2) h2 ?_ len
  intro Δ s e i hi
  exact hf (((Num.last R Γ0).lift Γ1.ext).lift e)
    ((Num.last R Γ1).lift e)
    hi

theorem bitComp3 (H : R.Models 0) {F : D → D → D → D → Prop}
    (hf : Def4 R F) (p0 p1 p2 : D) (len : R.le L (R.len a)) :
    ∃ w, R.le (R.len w) L ∧ ∀ i, ¬ R.le L i → (Bit R w i ↔ F p0 p1 p2 i) := by
  let Γ0 := base D
  have h0 : Γ0.sat (fun _ => R.zero) () := trivial
  let Γ1 := Γ0.push
  have h1 := Ctx.assign h0 p0
  let Γ2 := Γ1.push
  have h2 := Ctx.assign h1 p1
  let Γ3 := Γ2.push
  have h3 := Ctx.assign h2 p2
  refine bitComp H (Γ := Γ3) (G := fun y => F y.1.1.2 y.1.2 y.2) h3 ?_ len
  intro Δ s e i hi
  exact hf ((((Num.last R Γ0).lift Γ1.ext).lift Γ2.ext).lift e)
    (((Num.last R Γ1).lift Γ2.ext).lift e)
    ((Num.last R Γ2).lift e)
    hi

theorem bitComp4 (H : R.Models 0) {F : D → D → D → D → D → Prop}
    (hf : Def5 R F) (p0 p1 p2 p3 : D) (len : R.le L (R.len a)) :
    ∃ w, R.le (R.len w) L ∧ ∀ i, ¬ R.le L i → (Bit R w i ↔ F p0 p1 p2 p3 i) := by
  let Γ0 := base D
  have h0 : Γ0.sat (fun _ => R.zero) () := trivial
  let Γ1 := Γ0.push
  have h1 := Ctx.assign h0 p0
  let Γ2 := Γ1.push
  have h2 := Ctx.assign h1 p1
  let Γ3 := Γ2.push
  have h3 := Ctx.assign h2 p2
  let Γ4 := Γ3.push
  have h4 := Ctx.assign h3 p3
  refine bitComp H (Γ := Γ4) (G := fun y => F y.1.1.1.2 y.1.1.2 y.1.2 y.2) h4 ?_ len
  intro Δ s e i hi
  exact hf (((((Num.last R Γ0).lift Γ1.ext).lift Γ2.ext).lift Γ3.ext).lift e)
    ((((Num.last R Γ1).lift Γ2.ext).lift Γ3.ext).lift e)
    (((Num.last R Γ2).lift Γ3.ext).lift e)
    ((Num.last R Γ3).lift e)
    hi

theorem bitComp5 (H : R.Models 0) {F : D → D → D → D → D → D → Prop}
    (hf : Def6 R F) (p0 p1 p2 p3 p4 : D) (len : R.le L (R.len a)) :
    ∃ w, R.le (R.len w) L ∧ ∀ i, ¬ R.le L i → (Bit R w i ↔ F p0 p1 p2 p3 p4 i) := by
  let Γ0 := base D
  have h0 : Γ0.sat (fun _ => R.zero) () := trivial
  let Γ1 := Γ0.push
  have h1 := Ctx.assign h0 p0
  let Γ2 := Γ1.push
  have h2 := Ctx.assign h1 p1
  let Γ3 := Γ2.push
  have h3 := Ctx.assign h2 p2
  let Γ4 := Γ3.push
  have h4 := Ctx.assign h3 p3
  let Γ5 := Γ4.push
  have h5 := Ctx.assign h4 p4
  refine bitComp H (Γ := Γ5) (G := fun y => F y.1.1.1.1.2 y.1.1.1.2 y.1.1.2 y.1.2 y.2) h5 ?_ len
  intro Δ s e i hi
  exact hf ((((((Num.last R Γ0).lift Γ1.ext).lift Γ2.ext).lift Γ3.ext).lift Γ4.ext).lift e)
    (((((Num.last R Γ1).lift Γ2.ext).lift Γ3.ext).lift Γ4.ext).lift e)
    ((((Num.last R Γ2).lift Γ3.ext).lift Γ4.ext).lift e)
    (((Num.last R Γ3).lift Γ4.ext).lift e)
    ((Num.last R Γ4).lift e)
    hi

theorem bitComp6 (H : R.Models 0) {F : D → D → D → D → D → D → D → Prop}
    (hf : Def7 R F) (p0 p1 p2 p3 p4 p5 : D) (len : R.le L (R.len a)) :
    ∃ w, R.le (R.len w) L ∧ ∀ i, ¬ R.le L i → (Bit R w i ↔ F p0 p1 p2 p3 p4 p5 i) := by
  let Γ0 := base D
  have h0 : Γ0.sat (fun _ => R.zero) () := trivial
  let Γ1 := Γ0.push
  have h1 := Ctx.assign h0 p0
  let Γ2 := Γ1.push
  have h2 := Ctx.assign h1 p1
  let Γ3 := Γ2.push
  have h3 := Ctx.assign h2 p2
  let Γ4 := Γ3.push
  have h4 := Ctx.assign h3 p3
  let Γ5 := Γ4.push
  have h5 := Ctx.assign h4 p4
  let Γ6 := Γ5.push
  have h6 := Ctx.assign h5 p5
  refine bitComp H (Γ := Γ6) (G := fun y => F y.1.1.1.1.1.2 y.1.1.1.1.2 y.1.1.1.2 y.1.1.2 y.1.2 y.2) h6 ?_ len
  intro Δ s e i hi
  exact hf (((((((Num.last R Γ0).lift Γ1.ext).lift Γ2.ext).lift Γ3.ext).lift Γ4.ext).lift Γ5.ext).lift e)
    ((((((Num.last R Γ1).lift Γ2.ext).lift Γ3.ext).lift Γ4.ext).lift Γ5.ext).lift e)
    (((((Num.last R Γ2).lift Γ3.ext).lift Γ4.ext).lift Γ5.ext).lift e)
    ((((Num.last R Γ3).lift Γ4.ext).lift Γ5.ext).lift e)
    (((Num.last R Γ4).lift Γ5.ext).lift e)
    ((Num.last R Γ5).lift e)
    hi

end SIT.Sharp

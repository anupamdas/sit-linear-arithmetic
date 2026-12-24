import SIT.SharpLocalExist

/-!
Comparison of two runs, allowing a single event at position s to be
counted only in the second. The sum of the first run never exceeds
the length preceding s. No induction hypothesis mentions the oracle.
-/
namespace SIT.Sharp.LocalCount
open Semantics FragBuss FragDef
variable {D : Type} {R : Ops D} {z r a b i j k l m n s δ x y u v V W : D}

def Inside (R : Ops D) (a b s : D) : Prop :=
  R.le a s ∧ ¬R.le (R.add a b) s

def Pair (R : Ops D) (s δ a b x y : D) : Prop :=
  R.le x b ∧ (R.le a s → R.le (R.add a x) s) ∧ (¬R.le a s → x=R.zero) ∧
  (Inside R a b s → y=R.add x δ) ∧ (¬Inside R a b s → y=x)

theorem Pair.defn : Def6 R (Pair R) := by
  intro Γ s δ a b x y hs hδ ha hb hx hy
  have h := ha.leS hs
  have hi := h.and (((ha.add hb).leS hs).neg)
  exact (hx.leS hb).and ((h.imp ((ha.add hx).leS hs)).and
    ((h.neg.imp (hx.eqS (Num.zero R Γ))).and
    ((hi.imp (hy.eqS (hx.add hδ))).and (hi.neg.imp (hy.eqS hx)))))

theorem Pair.empty (H : R.Models 0) (s δ a : D) :
    Pair R s δ a R.zero R.zero R.zero := by
  unfold Pair Inside
  simp [H.discrete.add_zero,H.discrete.refl]

theorem Pair.concat (H : R.Models 0)
    (p : Pair R s δ a m x y) (q : Pair R s δ (R.add a m) n u v) :
    Pair R s δ a (R.add m n) (R.add x u) (R.add y v) := by
  have a1 := lo H a m
  have a2 := lo H (R.add a m) n
  obtain ⟨xm,hx,zx,ey,ny⟩ := p
  obtain ⟨un,hu,zu,ev,nv⟩ := q
  unfold Pair Inside
  rw [← H.discrete.add_assoc a m n]
  refine ⟨add_mono H xm un,?_,?_,?_,?_⟩
  · intro h
    by_cases h' : R.le (R.add a m) s
    · rw [← H.discrete.add_assoc]
      exact H.discrete.trans ((H.discrete.add_le _ _ _).mp
        ((left_add_le H _ _ _).mp xm)) (hu h')
    · rw [zu h',H.discrete.add_zero]
      exact hx h
  · intro h
    rw [zx h,zu (fun h' => h (H.discrete.trans a1 h')),H.discrete.add_zero]
  · rintro ⟨h,h'⟩
    by_cases hm : R.le (R.add a m) s
    · rw [ev ⟨hm,h'⟩,ny (fun t => t.2 hm),H.discrete.add_assoc]
    · rw [ey ⟨h,hm⟩,nv (fun t => hm t.1),H.discrete.add_assoc,
        H.discrete.add_assoc,H.discrete.add_comm δ u]
  · intro hout
    have l : ¬ Inside R a m s :=
      fun t => hout ⟨t.1,fun h => t.2 (H.discrete.trans a2 h)⟩
    have h : ¬ Inside R (R.add a m) n s :=
      fun t => hout ⟨H.discrete.trans a1 t.1,t.2⟩
    rw [ny l,nv h]

private theorem induct7 (H : R.Models 0) {F : D → D → D → D → D → D → D → D → Prop}
    (hf : Def8 R F) (a b c d e f g : D)
    (start : F a b c d e f g R.zero)
    (step : ∀ j, F a b c d e f g j → F a b c d e f g (R.succ j)) :
    ∀ j, F a b c d e f g j := by
  let Γ0 := base D
  have h0 : Γ0.sat (fun _ => R.zero) () := trivial
  let Γ1 := Γ0.push
  have h1 := Ctx.assign h0 a
  let Γ2 := Γ1.push
  have h2 := Ctx.assign h1 b
  let Γ3 := Γ2.push
  have h3 := Ctx.assign h2 c
  let Γ4 := Γ3.push
  have h4 := Ctx.assign h3 d
  let Γ5 := Γ4.push
  have h5 := Ctx.assign h4 e
  let Γ6 := Γ5.push
  have h6 := Ctx.assign h5 f
  let Γ7 := Γ6.push
  have h7 := Ctx.assign h6 g
  exact Sharp.induct H (Γ := Γ7)
    (F := fun x j => F x.1.1.1.1.1.1.2 x.1.1.1.1.1.2 x.1.1.1.1.2 x.1.1.1.2 x.1.1.2 x.1.2 x.2 j) h7
    (hf ((((((((Num.last R Γ0).lift Γ1.ext).lift Γ2.ext).lift Γ3.ext).lift Γ4.ext).lift Γ5.ext).lift Γ6.ext).lift Γ7.ext)
      (((((((Num.last R Γ1).lift Γ2.ext).lift Γ3.ext).lift Γ4.ext).lift Γ5.ext).lift Γ6.ext).lift Γ7.ext)
      ((((((Num.last R Γ2).lift Γ3.ext).lift Γ4.ext).lift Γ5.ext).lift Γ6.ext).lift Γ7.ext)
      (((((Num.last R Γ3).lift Γ4.ext).lift Γ5.ext).lift Γ6.ext).lift Γ7.ext)
      ((((Num.last R Γ4).lift Γ5.ext).lift Γ6.ext).lift Γ7.ext)
      (((Num.last R Γ5).lift Γ6.ext).lift Γ7.ext)
      ((Num.last R Γ6).lift Γ7.ext)
      (Num.last R Γ7)) start step

private def Inv (R : Ops D) (level : Nat) (z r a V W s δ i : D) : Prop :=
  R.le i r → ∀ u, R.le u (R.len z) → ∀ v, R.le v (R.len z) →
    Field R z r V i u → Field R z r W i v →
    Pair R s δ a (R.mul i (width R r level)) u v

private theorem Inv.defn (level : Nat) : Def8 R (Inv R level) := by
  intro Γ z r a V W s δ i hz hr ha hv hw hs hδ hi
  unfold Inv
  apply (hi.leS hr).imp
  apply hz.sharpAll
  intro Δ t f u hu
  apply (hz.lift f).sharpAll
  intro Θ t' g v hv'
  have e := f.comp g
  apply (Field.defn (hz.lift e) (hr.lift e) (hv.lift e) (hi.lift e) (hu.lift g)).imp
  apply (Field.defn (hz.lift e) (hr.lift e) (hw.lift e) (hi.lift e) hv').imp
  exact Pair.defn (hs.lift e) (hδ.lift e) (ha.lift e)
    ((hi.lift e).mul (width.num (hr.lift e) level)) (hu.lift g) hv'

variable {level : Nat} {P Q : D → Prop}

theorem Tree.bound (H : R.Models 0) (h : Tree R z r P level a x) :
    R.le x (width R r level) := by
  cases level with
  | zero =>
    rcases h with ⟨_,rfl⟩|⟨_,rfl⟩
    · exact H.discrete.refl _
    · exact H.discrete.least _
  | succ n => exact h.1

theorem Tree.compare (H : R.Models 0) (g : Good H z r level)
    (h : Tree R z r P level a x) (h' : Tree R z r Q level a y)
    (leaf : ∀ i, Inside R a (width R r level) i → ∀ v w,
      Tree R z r P 0 i v → Tree R z r Q 0 i w → Pair R s δ i R.one v w) :
    Pair R s δ a (width R r level) x y := by
  induction level generalizing a x y with
  | zero =>
    exact leaf a ⟨H.discrete.refl _,H.discrete.succ_gt _⟩ x y h h'
  | succ n ih =>
    let l := width R r n
    obtain ⟨hx,V,_,f,fx⟩ := h
    obtain ⟨hy,W,_,f',fy⟩ := h'
    have start : Inv R n z r a V W s δ R.zero := by
      intro _ u _ v _ fu fv
      rw [fu.zero H,fv.zero H,H.discrete.mul_comm R.zero,H.discrete.mul_zero]
      exact Pair.empty H _ _ _
    have step (i) (hi : Inv R n z r a V W s δ i) :
        Inv R n z r a V W s δ (R.succ i) := by
      intro ik j _ k _ fj fk
      have ir := H.discrete.trans (lo H i R.one) ik
      have iN := H.discrete.trans ir g.rn
      have lt : ¬R.le r i := fun hri => H.discrete.succ_gt i (H.discrete.trans ik hri)
      obtain ⟨u,hu,fu,d,_,td,fd⟩ := f i iN lt
      obtain ⟨v,hv,fv,e,_,te,fe⟩ := f' i iN lt
      have p := hi ir u hu v hv fu fv
      have sub : ∀ w, Inside R (R.add a (R.mul i l)) l w →
          Inside R a (width R r (n+1)) w := by
        intro w hw
        refine ⟨H.discrete.trans (lo H _ _) hw.1,fun hbad => hw.2 ?_⟩
        rw [H.discrete.add_assoc,← succ_mul H]
        exact H.discrete.trans ((left_add_le H _ _ _).mp (H.discrete.mul_mono l ik)) hbad
      have q := ih g.down td te (fun w hw => leaf w (sub w hw))
      rw [fj.unique H g.rn fd,fk.unique H g.rn fe,succ_mul H]
      exact p.concat H q
    have inv := induct7 H (F := Inv R n) (Inv.defn n) z r a V W s δ start step r
    exact inv (H.discrete.refl _) x (H.discrete.trans hx g.fits)
      y (H.discrete.trans hy g.fits) fx fy

theorem Count.compare (H : R.Models 0) (g : Budget.Block H (R.len z) b r)
    (h : Count R z b r P a x) (h' : Count R z b r Q a y)
    (leaf : ∀ i, Inside R a b i → ∀ v w,
      Tree R z r P 0 i v → Tree R z r Q 0 i w → Pair R s δ i R.one v w) :
    Pair R s δ a b x y := by
  by_cases small : b = R.one
  · subst b
    exact leaf a ⟨H.discrete.refl _,H.discrete.succ_gt _⟩ x y
      (h.2.resolve_right (fun t => t.1 rfl)).2 (h'.2.resolve_right (fun t => t.1 rfl)).2
  obtain ⟨eq,good⟩ := good_of_large H g small
  have u := (h.2.resolve_left (fun t => small t.1)).2
  have v := (h'.2.resolve_left (fun t => small t.1)).2
  rw [eq] at leaf ⊢
  exact Tree.compare H good u v leaf

end SIT.Sharp.LocalCount

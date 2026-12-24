import SIT.SharpCensusBase

/-! # Comparison of counts of equal subintervals, including across words -/
namespace SIT.Sharp.Census
open FragBuss FragDef Semantics Blocks
variable {D : Type} {R : Ops D} {m : World} {F : Kind}

def Hosted (R : Ops D) (C : D → D → Prop) :=
  ∀ {Γ : Ctx D} {σ : Val D} {x : Γ.X}, Γ.sat σ x →
    ∃ (Δ : Ctx D) (f : Δ.X → Γ.X) (y : Δ.X) (τ : Val D) (B : Δ.X → D → D → Prop),
      Ext Δ Γ f ∧ Δ.sat τ y ∧ f y=x ∧ RuleDef R Δ B ∧ B y=C

theorem Test.hosted (h : Test F) (raw z b r t w : m.D) :
    Hosted m.O (Stamped m F raw z b r t w) := by
  intro Γ σ x hx
  let A := Γ.push
  let B := A.push
  let C := B.push
  let D := C.push
  let E := D.push
  let U := E.push
  have hu := Ctx.assign (Ctx.assign (Ctx.assign (Ctx.assign
    (Ctx.assign (Ctx.assign hx raw) z) b) r) t) w
  let et := E.ext
  let er := D.ext.comp et
  let eb := C.ext.comp er
  let ez := B.ext.comp eb
  let ea := A.ext.comp ez
  let P : U.X → m.D → Prop := fun y => F m y.1.1.1.1.1.2
  have hp : TestDef m.O U P := fun {_ _} f {_} hj =>
    h.sharp (((Num.last m.O Γ).lift ea).lift f) hj
  have d : RuleDef m.O U (fun y => Reader m.O y.1.1.1.1.2 y.1.1.1.2 y.1.1.2 y.1.2 y.2 (P y)) := Reader.defn (P := P) ((Num.last m.O A).lift ez) ((Num.last m.O B).lift eb)
    ((Num.last m.O C).lift er) ((Num.last m.O D).lift et) (Num.last m.O E) hp
  refine ⟨U,_,_,_,fun y => Stamped m F y.1.1.1.1.1.2 y.1.1.1.1.2 y.1.1.1.2 y.1.1.2 y.1.2 y.2,
    Γ.ext.comp ea,hu,rfl,?_,rfl⟩
  exact fun {_ _} f {_ _} hi hc => (hc.leS hi).and (d f hi hc)

theorem emptyHosted (R : Ops D) : Hosted R (fun _ c => c=R.zero) :=
  fun {Γ σ x} hx => ⟨Γ,id,x,σ,fun _ _ c => c=R.zero,⟨Nat.le_refl _,fun h => h⟩,
    hx,rfl,fun {Δ _} _ {_ _} _ hc => hc.eqS (Num.zero R Δ),rfl⟩

variable {A B : D → D → Prop} {P Q : D → Prop} {a b n z u v k : D}

private def MatchAt (R : Ops D) (z n u k : D) (A B : D → D → Prop) (i : D) :=
  R.le i n → ∃ c, R.le c (R.len z) ∧ B i c ∧ A (R.add u i) (R.add k c)

theorem shift (H : R.Models 0) (ha : Hosted R A) (hb : Hosted R B)
    (la : PrefixLaw R v P A) (lb : PrefixLaw R n Q B) (start : A u k)
    (len : R.le (R.add u n) v) (small : R.le n (R.len z))
    (eq : ∀ i, ¬R.le n i → (P (R.add u i) ↔ Q i)) (e : A (R.add u n) a) (f : B n b) :
    a = R.add k b := by
  let S := base D
  let T := S.push.push.push.push
  have init : S.sat (fun _ => R.zero) () := trivial
  have hx := Ctx.assign (Ctx.assign (Ctx.assign (Ctx.assign init z) n) u) k
  obtain ⟨Δ,r,y,τ,F,g,hy,yy,dF,ey⟩ := ha hx
  obtain ⟨Γ,s,x,σ,G,h,hx',xx,dG,ex⟩ := hb hy
  let q := g.comp h
  let Z := ((Num.last R S).lift ((S.push.ext.comp S.push.push.ext).comp S.push.push.push.ext)).lift q
  let N := ((Num.last R S.push).lift (S.push.push.ext.comp S.push.push.push.ext)).lift q
  let U := ((Num.last R S.push.push).lift S.push.push.push.ext).lift q
  let K := (Num.last R S.push.push.push).lift q
  let I := fun w : Γ.X => MatchAt R (r (s w)).1.1.1.2 (r (s w)).1.1.2
    (r (s w)).1.2 (r (s w)).2 (F (s w)) (G w)
  have test : Pred R Γ.push (fun w => I w.1 w.2) := by
    have hi := Num.last R Γ
    unfold I MatchAt
    apply (hi.leS (N.lift Γ.ext)).imp
    apply (Z.lift Γ.ext).sharpEx
    intro Θ l j c hc
    exact (dG (Γ.ext.comp j) (hi.lift j) hc).and
      (dF (h.comp (Γ.ext.comp j)) ((U.lift (Γ.ext.comp j)).add (hi.lift j))
        ((K.lift (Γ.ext.comp j)).add hc))
  have st : ∀ i, I x i ↔ MatchAt R z n u k A B i := by
    intro i
    unfold I
    rw [xx,yy,ey,ex]
  have done : ∀ i, I x i := by
    apply Sharp.induct H hx' test
    · apply (st _).mpr
      intro _
      refine ⟨_,H.discrete.least _,lb.zero,?_⟩
      rwa [H.discrete.add_zero,H.discrete.add_zero]
    intro i ih
    apply (st _).mpr
    intro js
    have l := succ_not_le H js
    have up := H.discrete.trans (add_l H u js) len
    rw [Functional.Ops.succ,← H.discrete.add_assoc] at up
    obtain ⟨c,_,hc,ac⟩ := (st _).mp ih (H.discrete.trans (le_add H i R.one) js)
    obtain ⟨d,hd⟩ := lb.total _ js
    obtain ⟨p,hp⟩ := la.total _ up
    refine ⟨_,H.discrete.trans (lb.bound js hd) (H.discrete.trans js small),hd,?_⟩
    rw [Functional.Ops.succ,← H.discrete.add_assoc]
    have ps := la.step (succ_not_le H up) ac hp
    rw [eq i l] at ps
    rcases lb.step l hc hd with ⟨yes,ed⟩ | ⟨no,ed⟩
    · have ep := (ps.resolve_right (fun u => u.1 yes)).2
      rw [ed,Functional.Ops.succ,← H.discrete.add_assoc]
      rw [Functional.Ops.succ] at ep
      rw [← ep]
      exact hp
    · have ep := (ps.resolve_left (fun u => no u.1)).2
      rw [ed,← ep]
      exact hp
  obtain ⟨c,_,hc,ac⟩ := (st n).mp (done n) (H.discrete.refl _)
  rw [lb.unique (H.discrete.refl _) f hc]
  exact la.unique len e ac

end SIT.Sharp.Census

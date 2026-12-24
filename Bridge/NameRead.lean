import Bridge.NamePlan
import SIT.SharpGridDynamic
import Bridge.Label

/-! # Sharp row and verification-state tests for the comparison grid -/
namespace SIT.Sharp.Recast.Names
variable [View]
open QNames FragModal Semantics Words FragDef
noncomputable section
variable {m : World} {W : List Nat} {Γ : Ctx m.D}
    {Z B R I J K S : Fn Γ} {X Y Q : WFn m.h Γ} {G : Γ.X → m.R.Word → Prop}

theorem Raw.bind (W : List Nat) (hz : Num m.O Γ Z) (hb : Num m.O Γ B)
    (hr : Num m.O Γ R) (hi : Num m.O Γ I)
    (g : ∀ y, Budget.Block m.h (m.O.len (Z y)) (B y) (R y))
    (le : ∀ y, m.O.le (m.O.len (I y)) (B y))
    (h : ∀ {Δ : Ctx m.D} {s : Δ.X → Γ.X}, Ext Δ Γ s → ∀ {v : WFn m.h Δ},
      WordDef m Δ v → Pred m.O Δ (fun y => G (s y) (v y))) :
    Pred m.O Γ (fun y => ∃ v, Raw W m (Z y) (B y) (R y) (I y) v ∧ G y v) := by
  refine (Sharp.Names.Layout.bind (layout W) hz hb hr hi g le
    (G:=fun y w => ∃ u v, w=u ⋄ v ∧ u=m.R.word (headers W) ∧ G y v) ?_).congr ?_
  · intro Δ f e w hw
    apply hw.cut (F:=fun y u v => u=m.R.word (headers W) ∧ G (f y) v)
    intro Θ t a u v hu hv
    exact (hu.eq (.word _ _ _)).and (h (e.comp a) hv)
  · intro y
    constructor
    · rintro ⟨_,hw,_,v,rfl,rfl,t⟩
      exact ⟨v,hw,t⟩
    · rintro ⟨v,hv,t⟩
      exact ⟨_,hv,_,v,rfl,rfl,t⟩

omit [View] in
theorem branches {P : Rel Γ} (h : Pred m.O Γ P) {F : Γ.X → Bool → Prop}
    (f : ∀ d, Pred m.O Γ (fun y => F y d)) :
    Pred m.O Γ (fun y => F y (truth (P y))) := by
  refine ((h.and (f true)).or (h.neg.and (f false))).congr ?_
  intro y
  have v := truth_eq (P y)
  cases e : truth (P y) <;> rw [e] at v <;> simp_all

theorem advanceWord.defn (W : List Nat) (z b : Bool) (hx : WordDef m Γ X) :
    WordDef m Γ (fun y => advanceWord W z b (X y)) := by
  unfold advanceWord
  split
  · exact hx
  · exact (WordDef.word m Γ (part W b)).cat hx

omit [View] in
theorem args.defn (hx : WordDef m Γ X) (hy : WordDef m Γ Y) (i : Bool) :
    WordDef m Γ (fun y => args (X y) (Y y) i) := by
  cases i
  · exact hx
  · exact hy

namespace Programs
variable (p : Programs W)

theorem one_def (z b : Bool) (hx : WordDef m Γ X) :
    WordDef m Γ (fun y => p.one z b (X y)) := by
  unfold one
  split
  · exact .empty m Γ
  · exact WordDef.block (f:=fun y _ => X y) (fun _ => hx) _

theorem compare_def (z t b c a : Bool) (hx : WordDef m Γ X) (hy : WordDef m Γ Y) :
    WordDef m Γ (fun y => p.compare z t b c a (X y) (Y y)) := by
  unfold compare
  split
  · exact WordDef.block (f:=fun y => args (advanceWord W z b (X y)) (advanceWord W t c (Y y)))
      (args.defn (advanceWord.defn W z b hx) (advanceWord.defn W t c hy)) _
  split
  · exact WordDef.block (f:=fun y => args (X y) (Y y)) (args.defn hx hy) _
  split
  · exact WordDef.block (f:=fun y => args (X y) (Y y)) (args.defn hx hy) _
  · exact .empty m Γ

theorem run_def (z t b c a : Bool) (hx : WordDef m Γ X) (hy : WordDef m Γ Y) :
    WordDef m Γ (fun y => p.run z t b c a (X y) (Y y)) :=
  (p.one_def z b hx).cat ((p.one_def t c hy).cat (p.compare_def z t b c a hx hy))

theorem action_bind (hi : Num m.O Γ I) (hj : Num m.O Γ J) (hk : Num m.O Γ K)
    (hx : WordDef m Γ X) (hy : WordDef m Γ Y)
    (h : ∀ {v : WFn m.h Γ}, WordDef m Γ v → Pred m.O Γ (fun y => G y (v y))) :
    Pred m.O Γ (fun y => G y (p.action m (I y) (J y) (K y) (X y) (Y y))) := by
  let u := fun y => m.O.msp (I y) (m.O.succ (K y))
  let v := fun y => m.O.msp (J y) (m.O.succ (K y))
  let a := fun y => truth (u y ≠ v y)
  let b := fun y => truth (Bit m.O (I y) (K y))
  let c := fun y => truth (Bit m.O (J y) (K y))
  let t := fun y => truth (v y=m.O.zero)
  have hu := hi.msp hk.succ
  have hv := hj.msp hk.succ
  apply branches (hu.eqS (.zero _ _))
    (F:=fun y z => G y (p.run z (t y) (b y) (c y) (a y) (X y) (Y y)))
  intro z
  apply branches (hv.eqS (.zero _ _))
    (F:=fun y t => G y (p.run z t (b y) (c y) (a y) (X y) (Y y)))
  intro t
  apply branches (Bit.definable hi hk)
    (F:=fun y b => G y (p.run z t b (c y) (a y) (X y) (Y y)))
  intro b
  apply branches (Bit.definable hj hk)
    (F:=fun y c => G y (p.run z t b c (a y) (X y) (Y y)))
  intro c
  apply branches (hu.eqS hv).neg
    (F:=fun y a => G y (p.run z t b c a (X y) (Y y)))
  intro a
  exact h (p.run_def z t b c a hx hy)

variable (hz : Num m.O Γ Z) (hb : Num m.O Γ B) (hr : Num m.O Γ R)
    (hi : Num m.O Γ I) (hj : Num m.O Γ J)
    (g : ∀ y, Ready m (Z y) (B y) (R y) (I y) (J y))
include hz hb hr hi hj g

theorem dynamic : GridTape.Dynamic m Γ (fun y => p.rows m (Z y) (B y) (R y) (I y) (J y)) := by
  intro Δ f e s hs F hf
  have id' : Ext Δ Δ id := ⟨Nat.le_refl _,fun h => h⟩
  have h0 : WordDef m Δ (fun _ => p.init m) :=
    WordDef.block (f:=fun _ _ => m.R.word (word initialBody)) (fun _ => .word _ _ _) _
  have h := hs.eqS (Num.zero _ _)
  refine (((h.and (hf id' h0))).or (h.neg.and
    (((hi.lift e).add (hj.lift e)).sharpEx
      (F:=fun y k => m.O.add (s y) k=m.O.len (m.O.add (I (f y)) (J (f y))) ∧
        ∃ x, Raw W m (Z (f y)) (B (f y)) (R (f y)) (m.O.msp (I (f y)) (m.O.succ k)) x ∧
        ∃ v, Raw W m (Z (f y)) (B (f y)) (R (f y)) (m.O.msp (J (f y)) (m.O.succ k)) v ∧
          F y (p.action m (I (f y)) (J (f y)) k x v)) ?_))).congr ?_
  · intro Θ a d k hk
    have l := e.comp d
    apply (((hs.lift d).add hk).eqS (((hi.lift l).add (hj.lift l)).len)).and
    apply Raw.bind W (hz.lift l) (hb.lift l) (hr.lift l) ((hi.lift l).msp hk.succ)
      (fun _ => (g _).block) (fun _ => (g _).left _)
    intro Λ t u x hx
    have b := l.comp u
    apply Raw.bind W (hz.lift b) (hb.lift b) (hr.lift b) ((hj.lift b).msp (hk.lift u).succ)
      (fun _ => (g _).block) (fun _ => (g _).right _)
    intro Ψ w o v hv
    have c := b.comp o
    exact p.action_bind (hi.lift c) (hj.lift c) (hk.lift (u.comp o)) (hx.lift o) hv
      (G:=fun y => F (a (t (w y)))) (hf (d.comp (u.comp o)))
  · intro y
    constructor
    · rintro (⟨r,hf'⟩|⟨r,k,hk,l,x,hx,v,hv,hf'⟩)
      · exact ⟨_,Or.inl ⟨r,rfl⟩,hf'⟩
      · exact ⟨_,Or.inr ⟨r,k,hk,l,x,hx,v,hv,rfl⟩,hf'⟩
    · rintro ⟨_,(⟨r,rfl⟩|⟨r,k,hk,l,x,hx,v,hv,rfl⟩),hf'⟩
      · exact Or.inl ⟨r,hf'⟩
      · exact Or.inr ⟨r,k,hk,l,x,hx,v,hv,hf'⟩

omit hz hb hr hi hj g in
theorem flag_def (W : List Nat) (hi : Num m.O Γ I)
    (hq : WordDef m Γ Q) (hx : WordDef m Γ X) :
    Pred m.O Γ (fun y => ∀ z, Flag m.O (I y) z → Has W (Q y) (X y) z) := by
  have v := (WordDef.word m Γ (headers W)).cat hx
  have d := hi.eqS (.zero _ _)
  refine ((d.imp (hq.member (certificate.defn true v))).and
    (d.neg.imp (hq.member (certificate.defn false v)))).congr ?_
  intro y
  constructor
  · rintro ⟨f,k⟩ (_|_) e
    · exact k (fun h => Bool.false_ne_true (e.mp h))
    · exact f (e.mpr rfl)
  · intro h
    exact ⟨fun e => h true ⟨fun _ => rfl,fun _ => e⟩,
      fun n => h false ⟨fun e => False.elim (n e),fun e => False.elim (Bool.false_ne_true e)⟩⟩

theorem state_def (W : List Nat) (hs : Num m.O Γ S) (hq : Counted m Γ Q) :
    Pred m.O Γ (fun y => State W m (Z y) (B y) (R y) (I y) (J y) (S y) (Q y)) := by
  unfold State
  apply (Recast.local_good hq).and
  apply (hi.add hj).sharpAll
  intro Δ a e k hk
  apply (((hs.lift e).add hk).eqS (((hi.add hj).len.succ).lift e)).imp
  unfold Seen
  apply Raw.bind W (hz.lift e) (hb.lift e) (hr.lift e) ((hi.lift e).msp hk)
    (fun _ => (g _).block) (fun _ => (g _).left _)
  intro Θ t d x hx
  have b := e.comp d
  apply Raw.bind W (hz.lift b) (hb.lift b) (hr.lift b) ((hj.lift b).msp (hk.lift d))
    (fun _ => (g _).block) (fun _ => (g _).right _)
  intro Ψ w o v hv
  have c := b.comp o
  have q := hq.toWordDef.lift c
  have u := (hi.lift c).msp (hk.lift (d.comp o))
  have v := (hj.lift c).msp (hk.lift (d.comp o))
  have pre := WordDef.word m Ψ (headers W)
  exact (flag_def W u q (hx.lift o)).and ((flag_def W v q hv).and
    ((u.eqS v).neg.imp (q.member (separated.defn (pre.cat (hx.lift o)) (pre.cat hv)))))

end Programs
end
end SIT.Sharp.Recast.Names

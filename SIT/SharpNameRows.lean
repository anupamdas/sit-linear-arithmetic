import SIT.SharpNameIndex
import SIT.SharpFields

/-!
# Checking a comparison grid

Read both indices from high to low, taking |i+j| rows of digit steps.
A zero prefix always reuses the initial certificate. For two positive
prefixes use either distinct last bits, or the preceding separation and
the common bit. This induction is on a sharp assertion about fixed
output records. It does not quantify over derivations.
-/
namespace SIT.Sharp.Names
open FragBuss FragDef Semantics
variable {D : Type} {R : Ops D} {x y u v i j k s : D} {b c z : Bool}

def Flag (R : Ops D) (x : D) (z : Bool) := x = R.zero ↔ z = true

theorem flag (R : Ops D) (x : D) : ∃ z, Flag R x z := by
  by_cases h : x = R.zero
  · exact ⟨true,iff_of_true h rfl⟩
  · exact ⟨false,iff_of_false h (by decide)⟩

theorem Flag.unique (p : Flag R x b) (q : Flag R x c) : b=c := by
  have e := p.symm.trans q
  cases b <;> cases c <;> simp_all

theorem Flag.digit (H : R.Models 0) (h : Flag R x z) (b : Bool) :
    Flag R (twice R b x) (z && !b) := by
  cases b with
  | true => simp [Flag,twice,H.discrete.succ_ne_zero]
  | false =>
    simp only [Flag,twice,Bool.false_eq_true,if_false,Bool.not_false,Bool.and_true]
    unfold Flag at h
    rw [← h]
    constructor
    · intro e
      have l := le_add H x x
      rw [e] at l
      exact H.discrete.antisymm l (H.discrete.least _)
    · intro e
      rw [e,H.discrete.add_zero]

theorem reveal (H : R.Models 0) (i k : D) :
    ∃ b, (b=true ↔ Bit R i k) ∧ R.msp i k = twice R b (R.msp i (R.succ k)) := by
  by_cases h : Bit R i k
  · exact ⟨true,iff_of_true rfl h,h⟩
  · exact ⟨false,iff_of_false (by decide) h,(bit_even H).mp h⟩

def Cert (R : Ops D) (C : Bool → D → D → Prop) (s x : D) : Prop :=
  (x = R.zero → C true s x) ∧ (x ≠ R.zero → C false s x)

variable {C : Bool → D → D → Prop} {A : D → D → D → Prop}

theorem Cert.read (h : Cert R C s x) (f : Flag R x z) : C z s x := by
  cases z
  · exact h.2 (fun e => Bool.false_ne_true (f.mp e))
  · exact h.1 (f.mpr rfl)

theorem Cert.ofFlag (f : Flag R x z) (h : C z s x) : Cert R C s x := by
  constructor
  · intro hx
    exact (f.mp hx) ▸ h
  · intro hx
    exact (f.unique (iff_of_false hx (by decide) : Flag R x false)) ▸ h

def Row (R : Ops D) (C : Bool → D → D → Prop) (A : D → D → D → Prop) (s x y : D) : Prop :=
  Cert R C s x ∧ Cert R C s y ∧ (x ≠ y → A s x y)

structure Single (R : Ops D) (C : Bool → D → D → Prop) (s x u : D) : Prop where
  stop : u=R.zero → C true (R.succ s) u
  step : ∀ z b, Flag R x z → u ≠ R.zero → u = twice R b x →
    C z s x → C (z && !b) (R.succ s) u

structure Move (R : Ops D) (C : Bool → D → D → Prop) (A : D → D → D → Prop)
    (s x y u v : D) : Prop where
  left : Single R C s x u
  right : Single R C s y v
  opposite : ∀ z, Flag R u z → Flag R v (!z) →
    C z (R.succ s) u → C (!z) (R.succ s) v → A (R.succ s) u v
  last : ∀ b c, u ≠ R.zero → v ≠ R.zero → u = twice R b x → v = twice R c y →
    b ≠ c → A (R.succ s) u v
  equal : ∀ b, u ≠ R.zero → v ≠ R.zero → u = twice R b x → v = twice R b y →
    A s x y → A (R.succ s) u v

theorem Single.apply (H : R.Models 0) (m : Single R C s x u)
    (h : Cert R C s x) (e : u = twice R b x) : Cert R C (R.succ s) u := by
  by_cases t : u=R.zero
  · exact Cert.ofFlag (iff_of_true t rfl : Flag R u true) (m.stop t)
  obtain ⟨z,f⟩ := flag R x
  exact Cert.ofFlag (e.symm ▸ f.digit H b : Flag R u (z && !b))
    (m.step z b f t e (h.read f))

theorem Move.apply (H : R.Models 0) (m : Move R C A s x y u v)
    (h : Row R C A s x y) (eu : u = twice R b x) (ev : v = twice R c y) :
    Row R C A (R.succ s) u v := by
  have left := m.left.apply H h.1 eu
  have right := m.right.apply H h.2.1 ev
  refine ⟨left,right,fun ne => ?_⟩
  by_cases hu : u=R.zero
  · have hv : v≠R.zero := fun e => ne (hu.trans e.symm)
    exact m.opposite true (iff_of_true hu rfl) (iff_of_false hv (by decide))
      (left.1 hu) (right.2 hv)
  by_cases hv : v=R.zero
  · exact m.opposite false (iff_of_false hu (by decide)) (iff_of_true hv rfl)
      (left.2 hu) (right.1 hv)
  by_cases e : b=c
  · subst c
    exact m.equal b hu hv eu ev (h.2.2 (fun eq => ne
      (eu.trans ((congrArg (twice R b) eq).trans ev.symm))))
  exact m.last b c hu hv eu ev e

variable {Γ : Ctx D} {p : Γ.X} {σ : Val D} {I J S X Y : Fn Γ}
  {T : Γ.X → Bool → D → D → Prop} {B : Γ.X → D → D → D → Prop}

theorem Row.defn (ht : ∀ b, RuleDef R Γ (fun y => T y b))
    (hb : TransDef R Γ B) (hs : Num R Γ S) (hx : Num R Γ X) (hy : Num R Γ Y) :
    Pred R Γ (fun y => Row R (T y) (B y) (S y) (X y) (Y y)) := by
  have e : Ext Γ Γ (fun y => y) := ⟨Nat.le_refl _,fun h => h⟩
  have d {Z : Fn Γ} (hz : Num R Γ Z) :
      Pred R Γ (fun y => Cert R (T y) (S y) (Z y)) :=
    ((hz.eqS (Num.zero R Γ)).imp (ht true e hs hz)).and
      ((hz.eqS (Num.zero R Γ)).neg.imp (ht false e hs hz))
  exact (d hx).and ((d hy).and ((hx.eqS hy).neg.imp (hb e hs hx hy)))

def Grid (R : Ops D) (C : Bool → D → D → Prop) (A : D → D → D → Prop) (i j : D) :=
  C true R.zero R.zero ∧ ∀ s k, R.add (R.succ s) k = R.len (R.add i j) →
    Move R C A s (R.msp i (R.succ k)) (R.msp j (R.succ k)) (R.msp i k) (R.msp j k)

theorem Grid.all (H : R.Models 0) (hp : Γ.sat σ p) (hi : Num R Γ I) (hj : Num R Γ J)
    (ht : ∀ b, RuleDef R Γ (fun y => T y b)) (hb : TransDef R Γ B)
    (g : Grid R (T p) (B p) (I p) (J p)) :
    ∀ s k, R.le k (R.len (R.add (I p) (J p))) → R.add s k = R.len (R.add (I p) (J p)) →
      Row R (T p) (B p) s (R.msp (I p) k) (R.msp (J p) k) := by
  let L := fun y => R.len (R.add (I y) (J y))
  let F := fun y s => ∀ k, R.le k (L y) → R.add s k = L y →
    Row R (T y) (B y) s (R.msp (I y) k) (R.msp (J y) k)
  have hf : Pred R Γ.push (fun y => F y.1 y.2) := by
    unfold F L
    apply ((hi.add hj).lift Γ.ext).sharpAll
    intro Δ t f k hk
    have e := Γ.ext.comp f
    have hs := (Num.last R Γ).lift f
    apply ((hs.add hk).eqS (((hi.add hj).len).lift e)).imp
    exact Row.defn (Γ:=Δ) (T:=fun y => T (t y).1) (B:=fun y => B (t y).1) (fun b {_ _} e' {_ _} => ht b (e.comp e'))
      (hb.lift e) hs ((hi.lift e).msp hk) ((hj.lift e).msp hk)
  apply induct H (F:=F) hp hf
  · intro k _ eq
    rw [H.discrete.zero_add] at eq
    have li := H.len_mono (le_add H (I p) (J p))
    have lj := H.len_mono (le_add H (J p) (I p))
    rw [H.discrete.add_comm (J p)] at lj
    rw [eq,(msp_cut H).mpr li,(msp_cut H).mpr lj]
    have start := Cert.ofFlag (iff_of_true rfl rfl : Flag R R.zero true) g.1
    exact ⟨start,start,fun h => False.elim (h rfl)⟩
  · intro s ih k _ eq
    have link : R.add s (R.succ k) = L p := by
      rw [Functional.Ops.succ,H.discrete.add_comm k,← H.discrete.add_assoc]
      exact eq
    have le : R.le (R.succ k) (L p) :=
      (H.discrete.le_iff _ _).mpr ⟨s,(H.discrete.add_comm _ _).trans link⟩
    obtain ⟨_,_,eu⟩ := reveal H (I p) k
    obtain ⟨_,_,ev⟩ := reveal H (J p) k
    exact (g.2 s k eq).apply H (ih _ le link) eu ev

theorem Grid.finish (H : R.Models 0) (hp : Γ.sat σ p) (hi : Num R Γ I) (hj : Num R Γ J)
    (ht : ∀ b, RuleDef R Γ (fun y => T y b)) (hb : TransDef R Γ B)
    (g : Grid R (T p) (B p) (I p) (J p)) :
    Row R (T p) (B p) (R.len (R.add (I p) (J p))) (I p) (J p) := by
  have h := Grid.all (T:=T) H hp hi hj ht hb g _ R.zero (H.discrete.least _)
    (H.discrete.add_zero _)
  rw [H.toBasic.msp_zero,H.toBasic.msp_zero] at h
  exact h

theorem grid_bound (H : R.Models 0) (K : Nat) (i j : D) :
    let side := R.succ (R.len (R.add i j))
    R.le (R.mul side (R.mul (H.ring.emb K) side))
      (R.mul (H.ring.emb (K*(4*(289*289)))) (R.succ (R.add i j))) := by
  dsimp only
  rw [← H.discrete.mul_assoc,H.discrete.mul_comm _ (H.ring.emb K),H.discrete.mul_assoc]
  have h := mul_l H (H.ring.emb K) (Budget.nameGrid H (H.discrete.refl (R.len (R.add i j))))
  rw [← H.discrete.mul_assoc _ (H.ring.emb (4*(289*289))),← H.mul_eq (H.ring.emb K) (H.ring.emb (4*(289*289))),H.ring.mul_emb] at h
  exact h

end SIT.Sharp.Names

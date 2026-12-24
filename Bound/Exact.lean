import Bound.Graph
import Bound.Derivations

/-! # Closed instances of the unary obstruction with the concrete Σ₁ graph

The two choices merely select relational compilations. Every permitted
choice is required to express the given functional graph on all models
of the relevant presentation.
-/

namespace SIT.Parikh.BoxGraph
open Semantics Words FragBuss
noncomputable section

def H_code := (H_graph (graph OrdinaryH.checker) 4).choose
def MSP_code (s : Graph.Test) := (MSP_compilation (raise (graph s)) 4).choose

theorem H_code_shape : GraphShape H_code :=
  (H_graph (graph OrdinaryH.checker) 4).choose_spec.1

theorem MSP_code_shape (s : Graph.Test) : GraphShape (MSP_code s) :=
  (MSP_compilation (raise (graph s)) 4).choose_spec.1

theorem H_means {D : Type} (R : Functional.Ops D) (d : R.Discrete) :
    AtGraph R.graphs H_code (fun a b => R.sat (slots 4 a b) (graph OrdinaryH.checker)) :=
  (H_graph (graph OrdinaryH.checker) 4).choose_spec.2 R d

theorem MSP_means (s : Graph.Test) :
    Represents printer (MSP_code s) (raise (graph s)) 4 :=
  (MSP_compilation (raise (graph s)) 4).choose_spec.2

theorem H_standard (σ : Val ℕ) :
    standard.graphs.sat σ H_code ↔ σ 4 = code (boxed OrdinaryH.checker (σ 2)) :=
  (H_means _ standard_discrete σ).trans (standard_graph ..)

theorem MSP_standard (s : Graph.Test) (σ : Val ℕ) :
    standard.graphs.sat σ (MSP_code s) ↔ σ 4 = code (boxed s (σ 2)) :=
  (MSP_means s _ (printer_of_T (standard_models 0)) σ).trans
    ((raise_sat _ _ _).trans (standard_graph ..))

theorem MSP_names (s : Graph.Test) : NamesBox s (raise (graph s)) 4 :=
  fun _ b y => (literal_MSP s _ b).mp y

theorem H_actual :
    ¬Provable Arithmetic.base (totalSentence OrdinaryH.checker H_code) :=
  H_no_total _ _ _ (sigma _) (fun R h _ => H_means R h)
    (fun n b y => (literal_graph _ (kLine n) b).mp y)

theorem T_actual (i : ℕ) :
    ¬(FragPositive.T i).Proves
      (totalSentence (Rank.PairScan.test i) (MSP_code (Rank.PairScan.test i))) :=
  T_no_total i _ (MSP_code_shape _).1 _ _ (sigma _).rich
    (fun R h => MSP_means _ R (printer_of_T h)) (MSP_names _)

abbrev flat := Blocks.Parser.Flat.printed .pind
abbrev segmented := Blocks.Parser.printed .pind

theorem F_actual :
    ¬Blocks.Proves Blocks.S (totalSentence flat (MSP_code flat)) :=
  F_no_total (sigma _).rich (fun R h => MSP_means _ R (printer_of_T h)) (MSP_names _)

theorem D_actual :
    ¬Blocks.Proves Blocks.S (totalSentence segmented (MSP_code segmented)) :=
  D_no_total (sigma _).rich (fun R h => MSP_means _ R (printer_of_T h)) (MSP_names _)

theorem T_flat (i : ℕ) :
    ¬(FragPositive.T i).Proves (totalSentence flat (MSP_code flat)) :=
  T_on_S_no_total i Rank.Whole.calibrated (Blocks.Parser.Flat.bounded _)
    (Blocks.Parser.Flat.reads _) (MSP_code_shape _).1 (sigma _).rich
    (fun R h => MSP_means _ R (printer_of_T h)) (MSP_names _)

theorem T_segmented (i : ℕ) :
    ¬(FragPositive.T i).Proves (totalSentence segmented (MSP_code segmented)) :=
  T_on_S_no_total i Rank.Print.calibrated (Blocks.Parser.bounded _)
    (Blocks.Parser.reads _) (MSP_code_shape _).1 (sigma _).rich
    (fun R h => MSP_means _ R (printer_of_T h)) (MSP_names _)

/-- The concrete total assertions are true on standard numbers by D1. -/
theorem H_true : standard.graphs.Valid (totalSentence OrdinaryH.checker H_code) := by
  let t := OrdinaryH.checker
  have check (p a : ℕ) : FragModal.TestAt t standard.graphs p a ↔
      Checker.checkCode Arithmetic.base p a = true := by
    let σ := slots 3 p a
    exact (FragModal.sat_test t standard.graphs σ).symm.trans
      ((sat_nat _ _).trans (OrdinaryH.standard σ))
  intro σ
  apply (sat_total _ _ _ (H_means _ standard_discrete) σ).mpr
  intro p a y
  obtain ⟨l,A,_,rfl,u⟩ := Checker.checkCode_iff.mp ((check p a).mp y)
  obtain ⟨q,z⟩ := Checker.provable_iff_code.mp (OrdinaryH.d1 (A := A) ⟨l,u⟩)
  exact ⟨_,q,(literal_graph _ A _).mpr rfl,(check q _).mpr z⟩

theorem T_true (i : ℕ) : standard.graphs.Valid
    (totalSentence (Rank.PairScan.test i) (MSP_code (Rank.PairScan.test i))) := by
  let t := Rank.PairScan.test i
  have check := Rank.PairScan.Functional.witness_iff i
  intro σ
  apply (sat_total _ _ _ (MSP_means t _ (printer_of_T (standard_models i))) σ).mpr
  intro p a y
  obtain ⟨l,A,_,rfl,u⟩ := FragCheck.checkCode_iff.mp ((check p a).mp y)
  obtain ⟨q,z⟩ := (FragPositive.check_iff _).mp (Rank.PairScan.T_d1 (i := i) (A := A) ⟨l,u⟩)
  exact ⟨_,q,(literal_MSP _ A _).mpr rfl,(check q _).mpr z⟩

theorem S_true {t : Graph.Test} {P : Formula}
    (c : Blocks.Calibrated P Blocks.S) (u : Blocks.Reads P t.check)
    (d1 : ∀ {A}, Blocks.Proves Blocks.S A → Blocks.Proves Blocks.S (Blocks.B t A)) :
    standard.graphs.Valid (totalSentence t (MSP_code t)) := by
  have check (p a : ℕ) : FragModal.TestAt t standard.graphs p a ↔ Blocks.raw p a = true :=
    (S_test 0 u _ (standard_models 0) p a).symm.trans (Blocks.calibrated_S.mp c _ _)
  intro σ
  apply (sat_total _ _ _ (MSP_means t _ (printer_of_T (standard_models 0))) σ).mpr
  intro p a y
  have z := (check p a).mp y
  obtain ⟨_,A,_,rfl,_⟩ := Blocks.raw_iff.mp z
  obtain ⟨q,w⟩ := Blocks.standard_S.mpr (d1 (Blocks.standard_S.mp ⟨p,z⟩))
  exact ⟨_,q,(literal_MSP _ A _).mpr rfl,(check q _).mpr w⟩

theorem F_true : standard.graphs.Valid (totalSentence flat (MSP_code flat)) :=
  S_true Rank.Whole.calibrated (Blocks.Parser.Flat.reads _) Rank.Whole.d1

theorem D_true : standard.graphs.Valid (totalSentence segmented (MSP_code segmented)) :=
  S_true Rank.Print.calibrated (Blocks.Parser.reads _) Rank.Print.d1

def Independent (P : Fm → Prop) (A : Fm) := ¬P A ∧ ¬P (Form.neg A)

theorem H_independent : Independent (Provable Arithmetic.base)
    (totalSentence OrdinaryH.checker H_code) :=
  ⟨H_actual,fun h => (sat_nat _ _).mpr (Arithmetic.provable_valid h (fun _ => 0))
    (H_true (fun _ => 0))⟩

theorem T_independent (i : ℕ) : Independent (FragPositive.T i).Proves
    (totalSentence (Rank.PairScan.test i) (MSP_code (Rank.PairScan.test i))) :=
  ⟨T_actual i,fun h => FragPositive.valid_standard h (fun _ => 0) (T_true i _)⟩

theorem F_independent : Independent (Blocks.Proves Blocks.S) (totalSentence flat (MSP_code flat)) :=
  ⟨F_actual,fun h => Blocks.sound Blocks.standard_models h (fun _ => 0) (F_true _)⟩

theorem D_independent : Independent (Blocks.Proves Blocks.S)
    (totalSentence segmented (MSP_code segmented)) :=
  ⟨D_actual,fun h => Blocks.sound Blocks.standard_models h (fun _ => 0) (D_true _)⟩

theorem T_F_independent (i : ℕ) : Independent (FragPositive.T i).Proves
    (totalSentence flat (MSP_code flat)) :=
  ⟨T_flat i,fun h => FragPositive.valid_standard h (fun _ => 0) (F_true _)⟩

theorem T_D_independent (i : ℕ) : Independent (FragPositive.T i).Proves
    (totalSentence segmented (MSP_code segmented)) :=
  ⟨T_segmented i,fun h => FragPositive.valid_standard h (fun _ => 0) (D_true _)⟩

end
end SIT.Parikh.BoxGraph

/-! ## The four-place functional statement, without reference to a checker -/
namespace SIT.Parikh
open Semantics FragBuss Rank.Ultra
noncomputable section

def four {D : Type} (x y v w : D) : Val D
  | 0 => x
  | 1 => y
  | 2 => v
  | _ => w

def goal (A B : Formula) : Relation :=
  fun R x y v w => R.sat (four x y v w) A → R.sat (four x y v w) B

theorem sigma1_bounding {C : Theory} (c : Stable C) {A B : Formula}
    (h : A.bounded = true) (g : Sigma B) (e : Total C (goal A B)) :
    ∃ d, Bounded C (goal A B) d := by
  apply parikh c _ e
  constructor
  · intro D R U s x y v w z a
    have q : U.lift (four x y v w) = four x.val y.val v.val w.val := by
      funext i
      match i with
      | 0 | 1 | 2 | _+3 => rfl
    rw [← q] at a ⊢
    exact Sigma.up U s g _ (z ((U.bounded s h _).mpr a))
  · intro F x y v w z
    let τ : F.Values := fun i => four (x i) (y i) (v i) (w i)
    have q : F.lift τ = four (el x) (el y) (el v) (el w) := by
      funext i
      match i with
      | 0 | 1 | 2 | _+3 => rfl
    unfold goal at z
    rw [← q] at z
    exact Often.imp_iff.mpr fun m => (F.los B τ).mp (z ((F.los A τ).mpr m))

theorem H_sigma1_bounding {A B : Functional.Formula}
    (h : A.bounded = true) (g : SigmaH B)
    (e : ∀ {D : Type} (R : Functional.Ops D), R.Discrete → R.Induction →
      ∀ x y, ∃ v w, R.sat (four x y v w) A → R.sat (four x y v w) B) :
    ∃ d, ∀ {D : Type} (R : Functional.Ops D), R.Discrete → R.Induction →
      ∀ x y, ∃ v w, R.le v (quota R (R.add x y) d) ∧ R.le w (quota R (R.add x y) d) ∧
        (R.sat (four x y v w) A → R.sat (four x y v w) B) := by
  have t : Total full (goal (raise A) (raise B)) := by
    intro D R r x y
    obtain ⟨v,w,z⟩ := e R.toOps r.1.disc (reduct_ind r) x y
    exact ⟨v,w,fun a => (raise_sat R _ _).mpr (z ((raise_sat R _ _).mp a))⟩
  obtain ⟨d,k⟩ := sigma1_bounding full_stable ((raise_bounded A).trans h) g.rich t
  refine ⟨d,fun {D} R r u x y => ?_⟩
  obtain ⟨v,w,l,m,z⟩ := k (expand R) (expand_full r u) x y
  exact ⟨v,w,l,m,fun a => (raise_sat (expand R) _ _).mp (z ((raise_sat _ _ _).mpr a))⟩

/-- Returning the code alone already suffices for the contradiction. -/
theorem graph_only_obstruction {C : Theory} (c : Stable C) (m : C standard)
    (t : Graph.Test) {P G : Formula} {k j : ℕ} (h : P.bounded = true)
    (g : Sigma G)
    (cert : ∀ n, reads standard P k (Words.proofCode [kLine n]) (Words.code (kLine n)))
    (sound : NamesBox t G j) :
    ¬∀ {D : Type} (R : Ops D), C R → ∀ p x, reads R P k p x →
      ∃ b, reads R G j x b := by
  let Q : Relation := fun R p x b _ => reads R P k p x → reads R G j x b
  have move : Transfers Q := by
    constructor
    · intro D R U s p x b _ z a
      unfold reads at a ⊢
      rw [← slot_lift U p x] at a
      rw [← slot_lift U x b]
      exact Sigma.up U s g _ (z ((U.bounded s h _).mpr a))
    · intro F p x b _ z
      unfold Q at *
      simpa only [slot_los,Often.imp_iff] using z
  intro valid
  have all : Total C Q := by
    intro D R r p x
    by_cases q : reads R P k p x
    · obtain ⟨b,v⟩ := valid R r p x q
      exact ⟨b,R.zero,fun _ => v⟩
    · exact ⟨R.zero,R.zero,fun a => (q a).elim⟩
  obtain ⟨d,r⟩ := parikh c move all
  obtain ⟨b,_,le,_,u⟩ := r standard m (Words.proofCode [kLine d]) (Words.code (kLine d))
  rw [sound d b (u (cert d)),quota_nat] at le
  exact Nat.not_lt_of_le le (unary_gap d t)

end
end SIT.Parikh

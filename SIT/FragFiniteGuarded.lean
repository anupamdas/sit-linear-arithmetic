import SIT.FragFiniteRank
import SIT.FragPresentation
import SIT.FragLengthGraph

/-!
# Finite support and convergence for the guarded presentations

The union has the same finite arithmetic axioms and guards as its
fragments. It accepts exactly the matrices recognized at *some* rank.
This section compares literal proofs, including their numerical codes.
The eventual agreement on numerical inputs is a metatheorem, not a
rule equating provability predicates inside a model.
-/
namespace SIT.FragFinite.Guarded
open FragBuss FragPresentation FragRank FragLengthGraph Replay Words Form
variable {L a : Fm} {r : Ranks} {i j n c : Nat} {b : List Fm}
    {P : Type} {Γ p : List (Form P)}

def allRanks (L a : Fm) := (rank L a).isSome

def union (L : Fm) (hL : L.WF) : FragModal.Theory :=
  ⟨allRanks L,extension L,extension_wf hL,base_mem L⟩

theorem mono (h : i ≤ j) (ha : admits L i a = true) : admits L j a = true := by
  obtain ⟨r,hr,l⟩ := admits_iff.mp ha
  exact admits_iff.mpr ⟨r,hr,Nat.le_trans l h⟩

theorem sub (ha : admits L i a = true) : allRanks L a = true := by
  obtain ⟨r,hr,_⟩ := admits_iff.mp ha
  exact Option.isSome_iff_exists.mpr ⟨r,hr⟩

theorem rank_bound (hr : rank L a = some r) : r.pos ≤ a.len ∧ r.neg ≤ a.len := by
  induction a using rank.induct L generalizing r with
  | case1 a =>
    simp only [rank,Option.some.injEq] at hr
    subst r
    exact ⟨Nat.zero_le _,Nat.zero_le _⟩
  | case2 a ih =>
    cases e : rank L a with
    | none => simp [rank,e] at hr
    | some u =>
      simp [rank,e] at hr
      have h := ih e
      simp only [← hr,Ranks.flip,Form.len]
      omega
  | case3 a b ia ib | case4 a b ia ib =>
    cases e : rank L a <;> cases f : rank L b <;>
      simp [rank,rank.returnArrow,rank.returnIff,e,f] at hr
    have ha := ia e
    have hb := ib f
    simp only [← hr,Ranks.equiv,Ranks.arrow,Ranks.join,Ranks.flip,Form.len]
    omega
  | case5 => simp [rank] at hr
  | case6 x y a xy ih =>
    cases e : rank L a with
    | none => simp [rank,xy,e] at hr
    | some u =>
      simp [rank,xy,e] at hr
      have h := ih e
      simp only [← hr,Ranks.univ,Form.len,varLen]
      omega
  | case7 x g a test ih =>
    simp [rank,test] at hr
    have h := ih hr
    simp only [Form.len]
    omega
  | case8 x g a test => simp [rank,test] at hr
  | case9 x a no =>
    cases a <;> simp [rank] at hr
    exact (no _ _ rfl).elim

theorem of_len (ha : allRanks L a = true) (h : a.len ≤ i) : admits L i a = true := by
  obtain ⟨r,hr⟩ := Option.isSome_iff_exists.mp ha
  exact admits_iff.mpr ⟨r,hr,Nat.le_trans (rank_bound hr).1 h⟩

theorem derivation_mono (d : Derivation (FragCalc.H (admits L i) b P) Γ p)
    (h : i ≤ j) : Derivation (FragCalc.H (admits L j) b P) Γ p :=
  FragCalc.derivation_mono d (fun _ => mono h) (fun _ hm => hm)

theorem derivation_of_cost (d : Derivation (FragCalc.H (allRanks L) b P) Γ p)
    (hi : cost weight p / 4 ≤ i) :
    Derivation (FragCalc.H (admits L i) b P) Γ p :=
  transfer d (fun _ ha l => of_len ha (by omega))

theorem checker_mono (h : i ≤ j)
    (hp : FragCheck.checkCode (admits L i) b n c = true) :
    FragCheck.checkCode (admits L j) b n c = true := by
  obtain ⟨q,A,e,g,d⟩ := FragCheck.checkCode_iff.mp hp
  exact FragCheck.checkCode_iff.mpr ⟨q,A,e,g,derivation_mono d h⟩

theorem checker_eq (L : Fm) (b : List Fm) (n c : Nat) (hi : n.log2 / 16 ≤ i) :
    FragCheck.checkCode (admits L i) b n c = FragCheck.checkCode (allRanks L) b n c := by
  apply Bool.eq_iff_iff.mpr
  rw [FragCheck.checkCode_iff,FragCheck.checkCode_iff]
  constructor
  · rintro ⟨q,A,e,g,d⟩
    exact ⟨q,A,e,g,FragCalc.derivation_mono d (fun _ => sub) (fun _ h => h)⟩
  · rintro ⟨q,A,rfl,g,d⟩
    rw [cost_bits] at hi
    exact ⟨q,A,rfl,g,derivation_of_cost d (by omega)⟩

theorem checker_uniform (L : Fm) (i : Nat) :
    ∀ n < 2^(16*(i+1)), ∀ c, FragCheck.checkCode (admits L i) (extension L) n c =
      FragCheck.checkCode (allRanks L) (extension L) n c := by
  intro n hn c
  apply checker_eq
  by_cases e : n = 0
  · simp [e,Nat.log2_zero]
  · have h := (Nat.log2_lt e).mpr hn
    omega

variable {hL : L.WF}

theorem proves_mono (ha : (theory L hL i).Proves a) (h : i ≤ j) :
    (theory L hL j).Proves a :=
  FragCalc.Provable.mono ha (fun _ => mono h) (fun _ e => e)

theorem eventual_code (ha : (union L hL).Proves a) :
    ∃ p, FragCheck.checkCode (allRanks L) (extension L) p (code a) = true ∧
      ∀ i ≥ p.log2 / 16, FragCheck.checkCode (admits L i) (extension L) p (code a) = true := by
  obtain ⟨p,hp⟩ := FragCheck.provable_iff_code.mp ha
  exact ⟨p,hp,fun _ hi => (checker_eq _ _ _ _ hi).trans hp⟩

theorem proves_iff_eventual :
    (union L hL).Proves a ↔ ∃ i, ∀ j ≥ i, (theory L hL j).Proves a := by
  constructor
  · intro h
    obtain ⟨p,_,hp⟩ := eventual_code h
    exact ⟨_,fun _ l => FragCheck.provable_iff_code.mpr ⟨p,hp _ l⟩⟩
  · rintro ⟨i,h⟩
    exact FragCalc.Provable.mono (h i (Nat.le_refl _)) (fun _ => sub) (fun _ m => m)

theorem old_code (L : Fm) (h : Checker.checkCode Arithmetic.base n c = true)
    (hi : n.log2 / 16 ≤ i) :
    FragCheck.checkCode (admits L i) (extension L) n c = true := by
  obtain ⟨q,A,e,g,d⟩ := FragCheck.checkCode_iff.mp
    ((FragFinite.checker_eq _ _ _ hi).trans h)
  refine FragCheck.checkCode_iff.mpr ⟨q,A,e,g,FragCalc.derivation_mono d ?_ (base_mem L)⟩
  intro a u
  rwa [old_eq L i a (FragRank.bounded u)]

/-- This uses the checker for ordinary H in the *conclusion*. The host is
the guarded theory with the graph of length that was explicitly verified. -/
theorem sit_about_H :
    ∃ p, Checker.checkCode Arithmetic.base p (code (SITFormula OrdinaryH.checker)) = true ∧
      ∀ i ≥ p.log2 / 16, FragCheck.checkCode (admits lengthF i) (extension lengthF) p
        (code (SITFormula OrdinaryH.checker)) = true := by
  obtain ⟨p,hp,_⟩ := FragFinite.checked_sit_about_H
  exact ⟨p,hp,fun _ hi => old_code _ hp hi⟩

theorem full_expansion (cl : Clean L) (m : FragModal.Model (union L cl.wf)) :
    ∃ R : Ops m.D, (∀ i, R.Models i) ∧ R.graphs = m.M ∧ Means R L := by
  obtain ⟨R,e,h,g⟩ := expand m.hb cl.free
  refine ⟨R,?_,e.symm,g⟩
  intro i
  apply recover cl h g
  rw [← e]
  exact fun a ha => m.hi a (sub ha)

theorem union_iff_all_models (hw : a.WF) :
    (union lengthF length_wf).Proves a ↔
      ∀ {X : Type} (R : Ops X), (∀ i, R.Models i) → R.graphs.Valid a := by
  have cl : Clean lengthF := ⟨length_wf,length_omit,length_fresh⟩
  constructor
  · intro d X R h
    obtain ⟨j,hj⟩ := proves_iff_eventual.mp d
    have pos : 1 ≤ j+1 := by omega
    exact (FragPresentation.provable_iff cl
      (fun _ h => length_sat h pos) hw).mp (hj (j+1) (Nat.le_succ _)) R (h _)
  · intro h
    apply (FragModal.proves_iff _ hw).mpr
    intro m
    obtain ⟨R,hr,e,_⟩ := full_expansion cl m
    rw [← e]
    exact h R hr

theorem compactness (hw : a.WF) :
    (∀ {X : Type} (R : Ops X), (∀ i, R.Models i) → R.graphs.Valid a) ↔
      ∃ k, ∀ j ≥ k, ∀ {X : Type} (R : Ops X), R.Models j → R.graphs.Valid a := by
  constructor
  · intro h
    have cl : Clean lengthF := ⟨length_wf,length_omit,length_fresh⟩
    obtain ⟨k,hk⟩ := proves_iff_eventual.mp ((union_iff_all_models hw).mpr h)
    refine ⟨k+1,?_⟩
    intro j hj X R hi
    exact (FragPresentation.provable_iff cl
      (fun _ h => length_sat h (show 1 ≤ j by omega)) hw).mp
        (hk j (by omega)) R hi
  · rintro ⟨k,h⟩ X R hh
    exact h k (Nat.le_refl _) R (hh k)

end SIT.FragFinite.Guarded

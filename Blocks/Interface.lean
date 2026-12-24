import Blocks.Filter
import Blocks.Mixed

/-!
# Statements for exactly one bounded formula on both sides

The hypotheses here are separated by mathematical content. Standard
calibration is used for necessitation. Composition, replay and finite
separation are assertions about arbitrary models, not standard codes.
-/
namespace Blocks
open SIT SIT.Form SIT.Replay SIT.Words SIT.FragBuss SIT.Semantics
open Blocks.Graph (Formats formats_S formats_T)

variable {f : Formula} {t : Graph.Test} {C : Calculus Fm Nat} {A : Fm}

def Calibrated (f : Formula) (C : Calculus Fm Nat) :=
  ∀ p a : Nat, FragBuss.standard.sat (pair p a) f ↔ Plain.Segments.Certified C p a

theorem calibrated_S :
    Calibrated f S ↔ ∀ p a, FragBuss.standard.sat (pair p a) f ↔ raw p a = true := by
  simp only [Calibrated,Plain.Segments.certified_S]

theorem calibrated_T (i : Nat) : Calibrated f (T i) ↔
    ∀ p a, FragBuss.standard.sat (pair p a) f ↔ FragPositive.checkCode i p a = true := by
  simp only [Calibrated,Plain.Segments.certified_T]

theorem Calibrated.box (e : Calibrated f C) (hc : Formats C) (h : Reads f t.check)
    (A : Fm) (σ : Val Nat) : FragBuss.standard.graphs.sat σ (B t A) ↔ Proves C A :=
  (h.nat _ _).trans ((exists_congr (fun p =>
    (e p _).trans (Plain.Segments.certified_iff hc))).trans (Plain.certified_proves hc))

theorem Calibrated.correct (e : Calibrated f S) (h : Reads f t.check) : Correct (B t) :=
  e.box formats_S h

theorem Calibrated.nS (e : Calibrated f S) (h : Reads f t.check) (hb : f.bounded = true) :
    Necessitation t :=
  h.necessitation hb (fun _ _ hp σ => (e.box formats_S h _ σ).mpr hp)

theorem Calibrated.nT (i : Nat) (e : Calibrated f (T i)) (h : Reads f t.check)
    (hb : f.bounded = true) : Necessitation t :=
  h.necessitation hb (fun _ hw hp σ => (e.box (formats_T i) h _ σ).mpr (T_extends i hw hp))

def ModelMP (f : Formula) :=
  ∀ (m : World), PInduction m.O → ∀ (A C : Fm) (p q : m.D),
    m.O.sat (pair p (m.std.emb (code (imp A C)))) f →
    m.O.sat (pair q (m.std.emb (code A))) f →
    ∃ r, m.O.sat (pair r (m.std.emb (code C))) f

def ModelGen (f : Formula) :=
  ∀ (m : World), PInduction m.O → ∀ (A : Fm) (i : Nat) (p : m.D),
    m.O.sat (pair p (m.std.emb (code A))) f →
    ∃ r, m.O.sat (pair r (m.std.emb (code (all i A)))) f

def ModelReplay (f : Formula) (t : Graph.Test) (A : Fm) :=
  ∀ (m : World), m.O.Models 0 → ∀ (p : m.D),
    m.O.sat (pair p (m.std.emb (code A))) f →
    ∃ r, m.O.sat (pair r (m.std.emb (code (Cut.JBox t A)))) f

theorem ModelMP.d2 (mp : ModelMP f) (h : Reads f t.check) (A C : Fm) :
    Proves S (imp (B t (imp A C)) (imp (B t A) (B t C))) := by
  refine Blocks.complete (a := imp (B t (imp A C)) (imp (B t A) (B t C)))
    ⟨B_wf _ _,B_wf _ _,B_wf _ _⟩ ?_
  intro D _ M hm σ
  obtain ⟨R,rfl,b,l,j⟩ := Blocks.expansion.mp hm
  let m : World := ⟨D,R,b,l⟩
  change m.M.sat σ _
  rw [Str.sat,Str.sat,h.box m,h.box m,h.box m]
  exact fun ⟨p,u⟩ ⟨q,v⟩ => mp m j A C p q u v

theorem ModelMP.distribution (mp : ModelMP f) (h : Reads f t.check) : Distribution t := by
  intro A C
  exact T_extends 0 (a := imp (B t (imp A C)) (imp (B t A) (B t C)))
    ⟨B_wf _ _,B_wf _ _,B_wf _ _⟩ (mp.d2 h A C)

theorem ModelGen.rule (gen : ModelGen f) (h : Reads f t.check) (i : Nat) (A : Fm) :
    Proves S (imp (B t A) (B t (all i A))) := by
  refine Blocks.complete (a := imp (B t A) (B t (all i A))) ⟨B_wf _ _,B_wf _ _⟩ ?_
  intro D _ M hm σ
  obtain ⟨R,rfl,b,l,j⟩ := Blocks.expansion.mp hm
  let m : World := ⟨D,R,b,l⟩
  change m.M.sat σ _
  rw [Str.sat,h.box m,h.box m]
  exact fun ⟨p,u⟩ => gen m j A i p u

theorem ModelReplay.mixed (r : ModelReplay f t A) (h : Reads f t.check) : MixedAt t A := by
  apply (T_iff 0 (a := imp (B t A) (B t (Cut.JBox t A))) ⟨B_wf _ _,B_wf _ _⟩).mpr
  intro D R H σ
  let m : World := ⟨D,R,H.toBasic,Sharp.means_length H⟩
  change m.M.sat σ _
  rw [Str.sat,h.box m,h.box m]
  exact fun ⟨p,u⟩ => r m H p u

theorem laws (e : Calibrated f S) (h : Reads f t.check)
    (hb : f.bounded = true) (mp : ModelMP f) (gen : ModelGen f) : Fixed (B t) :=
  ⟨fun _ hp => h.reflect hb (fun σ => (e.correct h _ σ).mpr hp),
    mp.d2 h,gen.rule h⟩

theorem match_T (i : Nat) (e : Calibrated f (T i)) (h : Reads f t.check)
    (hb : f.bounded = true) (mp : ModelMP f) (r : ModelReplay f t (g t)) :
    Proves (T 0) (sit (B t)) ∧ Proves (T i) (sit (B t)) :=
  let z := mixed_sit h hb (e.nT i h hb) (mp.distribution h) (r.mixed h)
  ⟨z 0,z i⟩

theorem match_S (e : Calibrated f S) (h : Reads f t.check)
    (hb : f.bounded = true) (mp : ModelMP f) (r : ModelReplay f t (g t))
    (sep : FiniteSeparation (B t) truth) :
    (∀ i, Proves (T i) (sit (B t))) ∧ ¬ Proves S (sit (B t)) :=
  ⟨mixed_sit h hb (e.nS h hb) (mp.distribution h) (r.mixed h),
    negative_sit (e.correct h) sep⟩

end Blocks


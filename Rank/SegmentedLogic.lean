import Rank.SegmentedResult
/-! # Exact consequence for the segmented box

Boolean combinations here are built out of assertions that specified
standard formulas have proofs. The formulas themselves may contain boxes.
The context in 'available' is a list of extra initial lines, with the
unrestricted generalization rule of the given Hilbert calculus.
-/
namespace Rank.Segmented

open SIT SIT.Semantics SIT.Form Blocks Blocks.Parser
open Rank.Gap.Check

noncomputable section



inductive Test where
  | claim : Fm → Test
  | deny : Test → Test
  | arrow : Test → Test → Test

def Test.holds (Γ : Fm → Prop) : Test → Prop
  | .claim a => Γ a
  | .deny t => ¬t.holds Γ
  | .arrow t u => t.holds Γ → u.holds Γ

def Test.sentence : Test → Fm
  | .claim a => D a
  | .deny t => neg t.sentence
  | .arrow t u => imp t.sentence u.sentence

theorem Test.wf (t : Test) : t.sentence.WF := by
  induction t with
  | claim => exact B_wf _ _
  | deny _ ih => exact ih
  | arrow _ _ u v => exact ⟨u,v⟩

theorem Test.read {X : Type} (M : Str X) (σ : Val X) (t : Test) :
    M.sat σ t.sentence ↔ t.holds (fun a => M.sat σ (D a)) := by
  induction t with
  | claim => rfl
  | deny _ ih => exact not_congr ih
  | arrow _ _ u v => exact imp_congr u v

theorem atAssignment {X : Type} {M : Str X} (h : RelModels M) (σ : Val X) :
    Closed (fun a => M.sat σ (D a)) :=
  ⟨fun _ p => sound h (Engine.laws.d1 _ p) σ,
    fun a b v e => sound h (Engine.laws.d2 a b) σ v e,
    fun i a v => sound h (Engine.laws.gen i a) σ v⟩

theorem boolean_iff (t : Test) :
    Proves S t.sentence ↔ ∀ Γ, Closed Γ → t.holds Γ := by
  constructor
  · intro p Γ h
    obtain ⟨X,⟨x⟩,M,f,r⟩ := (traces Γ).mpr h
    let σ : Val X := fun _ => x
    have e : (fun a => M.sat σ (D a)) = Γ := funext fun a => propext (r a σ)
    exact e ▸ (t.read M σ).mp (sound f p σ)
  intro k
  exact Blocks.complete t.wf (fun M h σ => (t.read M σ).mpr (k _ (atAssignment h σ)))

open SIT.Replay (Derivation)

def available (ps : List Fm) (a : Fm) :=
  ∃ l, Derivation S ps l ∧ a ∈ ps ++ l

theorem initial {ps : List Fm} {a : Fm} (h : a ∈ ps) : available ps a :=
  ⟨[],.nil,List.mem_append.mpr (.inl h)⟩

theorem deductive (ps : List Fm) : Closed (available ps) := by
  constructor
  · rintro a ⟨p,h⟩
    exact ⟨_,h.weaken (by simp),by simp⟩
  · rintro a b ⟨l,p,h⟩ ⟨r,q,k⟩
    have i : a ∈ ps ++ (l ++ r) := by simp only [List.mem_append] at *; tauto
    have g : imp a b ∈ ps ++ (l ++ r) := by simp only [List.mem_append] at *; tauto
    exact ⟨_,(p.append_independent q).snoc (.mp i g),by simp⟩
  rintro i a ⟨l,p,h⟩
  exact ⟨_,p.snoc (.gen i h),List.mem_append_right _ (List.mem_append_right _ (List.mem_singleton_self _))⟩

theorem least {Γ : Fm → Prop} (d : Closed Γ) {ps : List Fm} (g : ∀ a ∈ ps, Γ a)
    {b : Fm} (u : available ps b) : Γ b := by
  obtain ⟨l,p,h⟩ := u
  induction p generalizing b with
  | nil => exact g _ (by simpa using h)
  | @snoc l a _ t ih =>
    rw [← List.append_assoc] at h
    rcases List.mem_append.mp h with e|e
    · exact ih e
    cases List.mem_singleton.mp e
    cases t with
    | ax k => exact d.thm a ⟨[],.snoc .nil (.ax k)⟩
    | mp r s => exact d.mp _ _ (ih s) (ih r)
    | gen i q => exact d.gen i _ (ih q)

theorem imp_iff (a b : Fm) : Proves S (imp (D a) (D b)) ↔ available [a] b := by
  apply (boolean_iff (.arrow (.claim a) (.claim b))).trans
  constructor
  · intro h
    exact h _ (deductive [a]) (initial (by simp))
  intro q Γ d
  exact fun h => least d (ps := [a]) (by simpa using h) q

theorem d3_iff (a : Fm) : Proves S (d3 D a) ↔ available [a] (D a) :=
  imp_iff a _

theorem con_no_box : ¬available [C] (D C) :=
  mt (d3_iff C).mpr negative.2

end
end Rank.Segmented


import Rank.CheckRefute

/-!
Pointed compactness for the ordinary ambient arithmetic. A single element
must satisfy every member of a countable unary type. Use the existing
Henkin construction with the element at name 0. Every requested witness
is assigned to a strictly positive name, preserving this element.
-/
namespace Rank.Gap.Check

open SIT SIT.FragBuss SIT.FragDef SIT.Semantics SIT.Words Blocks.Parser Blocks.Plain Rank.Engine Rank.Warp
open scoped SIT.Sharp
open SIT.Sharp.Recast
noncomputable section
variable {m : Engine} {s : m.X} {d : Outside} {k j : ℕ} [Engine.Wide m] {x y z n : m.X}

open Rank.Print Form


abbrev UnaryTest := ∀ d : Outside, Y d → Prop

theorem at_zero {U : UnaryTest} (g : FormulaFor (fun d σ => U d (σ 5))) :
    FormulaFor (fun d σ => U d (σ 0)) := by
  apply (((FormulaFor.equality 5 0).impl g).all 5).congr
  intro d σ
  simp only [set_self,set_other (by decide : 0≠5)]
  exact ⟨fun h => h _ rfl,by rintro h _ rfl; exact h⟩

namespace Point
open SIT.FragCalc.Frame

local instance : Aux.Index Empty := ⟨(fun i => nomatch i), by intro i; cases i⟩

variable {F : ℕ → Fm}

theorem assign (d : Outside) (x : Y d) (n : ℕ) :
    ∃ σ : Val d.D, σ 0 = x ∧ ∀ z ∈ Henkin.stage bot n, d.M.sat σ z := by
  induction n with
  | zero =>
    refine ⟨fun _ => x,rfl,?_⟩
    intro z h
    obtain rfl := List.mem_singleton.mp h
    exact fun q => q (fun _ => rfl)
  | succ n ih =>
    rw [Henkin.stage]
    unfold Henkin.nextList
    split
    · next a =>
      let r := Classical.choose a
      let Γ := Henkin.stage (bot : Fm) n
      let y := r.fresh Γ
      obtain ⟨σ,l,g⟩ := ih
      have hy : y ∉ r.names Γ := r.outside Γ
      have yp : 0 ≠ y := (Nat.zero_lt_succ _).ne
      simp only [Henkin.Request.names,List.mem_cons,List.mem_append,not_or] at hy
      by_cases e : d.M.sat σ (ex r.x r.body)
      · obtain ⟨w,p⟩ := (Str.sat_ex ..).mp e
        refine ⟨set σ y w,(set_other yp ..).trans l,?_⟩
        intro z h
        rcases List.mem_cons.mp h with rfl | h
        · intro _
          apply (Str.sat_ex ..).mpr
          refine ⟨w,(Str.sat_conj ..).mpr ⟨?_,?_⟩⟩
          · change set (set σ y w) r.x w r.x = set (set σ y w) r.x w y
            rw [set_self,set_other hy.1,set_self]
          refine (d.M.sat_free _ ?_).mp p
          intro i v
          have t : i ≠ y := by rintro rfl; exact v (fresh_of_not_mem_vars hy.2.2.1)
          by_cases b : i=r.x
          · rw [b,set_self,set_self]
          rw [set_other b,set_other b,set_other t]
        have t : y ∉ z.vars := fun v => hy.2.2.2 (List.mem_flatMap.mpr ⟨z,h,v⟩)
        refine (d.M.sat_free _ ?_).mp (g _ h)
        intro i v
        have u : i ≠ y := by rintro rfl; exact v (fresh_of_not_mem_vars t)
        rw [set_other u]
      refine ⟨σ,l,?_⟩
      intro z h
      rcases List.mem_cons.mp h with rfl | h
      · exact fun t => (e t).elim
      exact g z h
    exact ih

def theory (F : ℕ → Fm) (z : Fm) :=
  Henkin.union bot z ∨ Blocks.Proves Blocks.S z ∨ ∃ i, z = F i

theorem finite {z : Fm} (p : Ded Blocks.noInd Blocks.base (theory F) z) :
    ∃ n : ℕ, ∀ (d : Outside) (σ : Val d.D),
      (∀ a ∈ Henkin.stage bot n, d.M.sat σ a) →
      (∀ i ≤ n, d.M.sat σ (F i)) → d.M.sat σ z := by
  induction p with
  | thm h =>
    have b : Blocks.Only [] := by simp [Blocks.Only]
    exact ⟨0,fun d σ _ _ => Blocks.sound ((Blocks.models_iff d.h d.hl).mpr d.poly)
      (b.proof h) σ⟩
  | hyp h =>
    rcases h with ⟨n,h⟩ | h | ⟨i,rfl⟩
    · exact ⟨n,fun _ _ g _ => g _ h⟩
    · exact ⟨0,fun d σ _ _ => Blocks.sound ((Blocks.models_iff d.h d.hl).mpr d.poly) h σ⟩
    exact ⟨i,fun _ _ _ a => a _ le_rfl⟩
  | mp _ _ h g =>
    obtain ⟨i,a⟩ := h
    obtain ⟨j,b⟩ := g
    refine ⟨max i j,fun d σ r t => ?_⟩
    have l := Nat.le_max_left i j
    have u := Nat.le_max_right i j
    exact a d σ (fun _ h => r _ (Henkin.mono l _ h)) (fun _ h => t _ (h.trans l))
      (b d σ (fun _ h => r _ (Henkin.mono u _ h)) (fun _ h => t _ (h.trans u)))

theorem compact {U : ℕ → UnaryTest}
    (a : ∀ i, FormulaFor (fun d σ => U i d (σ 0)))
    (e : ∀ n : ℕ, ∃ d : Outside, ∃ x : Y d, ∀ i ≤ n, U i d x) :
    ∃ d : Outside, ∃ x : Y d, ∀ i, U i d x := by
  let f (i : ℕ) := (a i).choose
  have good (i : ℕ) : (f i).WF := (a i).choose_spec.1
  have sat (i : ℕ) (d : Outside) (σ : Val d.D) :
      d.M.sat σ (f i) ↔ U i d (σ 0) := (a i).choose_spec.2 d σ
  have no : ¬ Ded Blocks.noInd Blocks.base (theory f) bot := by
    intro p
    obtain ⟨n,q⟩ := finite p
    obtain ⟨d,x,g⟩ := e n
    obtain ⟨σ,b,t⟩ := assign d x n
    exact q d σ t (fun i l => (sat ..).mpr (by rw [b]; exact g i l)) (fun _ => rfl)
  obtain ⟨w,r,_⟩ := SIT.FragCalc.Frame.extend no
  have rich : Rich w := Henkin.rich (a := bot) (fun z hz => r z (.inl hz))
  have holds (z : Fm) (hz : z.WF) (u : theory f z) : w.model.sat w.name z := by
    have g := (w.matches_model.truth rich z hz).mp (r z u)
    apply (Aux.sat_embed w.model w.interp w.name z).mp
    rwa [embed_empty]
  have truth (l : List Fm) (h : Blocks.Only l) : w.model.Models (l ++ Blocks.base) :=
    FragCalc.base_of_world (ι := Blocks.noInd) h.base_wf
      (fun z hz t => holds z hz (.inr (.inl (h.proof t))))
  have rel : Blocks.RelModels w.model := by
    refine ⟨truth [] (by simp [Blocks.Only]),?_⟩
    exact fun z hz => truth [z] (by simpa [Blocks.Only]) z (by simp)
  obtain ⟨R,b,h,l,p⟩ := (Blocks.expansion (M := w.model)).mp rel
  let d : Outside := ⟨⟨_,R,h,l⟩,p⟩
  refine ⟨d,w.name 0,fun i => (sat i d w.name).mp ?_⟩
  change R.graphs.sat w.name (f i)
  rw [b]
  exact holds _ (good i) (.inr (.inr ⟨i,rfl⟩))

end Point
end
end Rank.Gap.Check

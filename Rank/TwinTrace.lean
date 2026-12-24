import Rank.TwinFinite
/-! # Exact simultaneous trace theorem for F and D -/
namespace Rank.Joint

open SIT SIT.Semantics SIT.Form Blocks Blocks.Parser
open Rank.Gap Rank.Gap.Check
open Rank.Segmented (D)
noncomputable section

variable {X Y : Fm → Prop}

theorem divide {l : List Fm} (h : Compact.Part (fun a => Req F X a ∨ Req D Y a) l) :
    ∃ r s, Compact.Part (Req F X) r ∧ Compact.Part (Req D Y) s ∧
      ∀ a ∈ l, a ∈ r ∨ a ∈ s := by
  induction l with
  | nil => exact ⟨[],[],by simp [Compact.Part]⟩
  | cons a l ih =>
    obtain ⟨r,s,p,q,e⟩ := ih (fun _ t => h _ (List.mem_cons_of_mem _ t))
    rcases h a (by simp) with t|t
    · refine ⟨a::r,s,?_,q,?_⟩
      · exact fun b k => (List.mem_cons.mp k).elim (fun u => u.symm ▸ t) (p b)
      intro b k
      rcases List.mem_cons.mp k with rfl|u
      · exact .inl (by simp)
      exact (e _ u).imp_left (List.mem_cons_of_mem _)
    refine ⟨r,a::s,p,?_,?_⟩
    · exact fun b k => (List.mem_cons.mp k).elim (fun u => u.symm ▸ t) (q b)
    intro b k
    rcases List.mem_cons.mp k with rfl|u
    · exact .inr (by simp)
    exact (e _ u).imp_right (List.mem_cons_of_mem _)

theorem realize (d : Admissible X Y) :
    ∃ (Z : Type) (_ : Nonempty Z) (M : Str Z), RelModels M ∧ IsTrace M F X ∧ IsTrace M D Y := by
  let R a := Req F X a ∨ Req D Y a
  have good : ∀ a, R a → a.WF := by
    rintro a (h|h) <;> cases h with
    | pind p => exact p.wf
    | pos => exact B_wf _ _
    | neg => exact B_wf _ _
  have fin : ∀ l, Compact.Part R l → ∃ (Z : Type) (_ : Nonempty Z) (M : Str Z),
      M.Models (l ++ Blocks.base) ∧ FragCalc.Induction noInd M := by
    intro l p
    obtain ⟨r,s,i,j,k⟩ := divide p
    obtain ⟨pf,nf,hf,uf,f⟩ := Req.reduce i
    obtain ⟨pd,nd,hd,ud,g⟩ := Req.reduce j
    obtain ⟨Z,h,M,u,a,b,c,e⟩ := finite_pair d pf nf pd nd hf uf hd ud
    refine ⟨Z,h,M,?_,fun _ he => by contradiction⟩
    intro z t
    rcases List.mem_append.mp t with v|v
    · exact (k z v).elim (f M u a b z) (g M u c e z)
    exact u.fixed z v
  obtain ⟨Z,u,M,b,_,h⟩ := Compact.compactness base_good good fin
  refine ⟨Z,u,M,⟨b,fun a p => h a (.inl (.pind p))⟩,?_,?_⟩
  · intro a σ
    exact ⟨fun t => Classical.byContradiction fun n => h _ (.inl (.neg n)) σ t,
      fun v => h _ (.inl (.pos v)) σ⟩
  intro a σ
  exact ⟨fun t => Classical.byContradiction fun n => h _ (.inr (.neg n)) σ t,
    fun v => h _ (.inr (.pos v)) σ⟩

theorem necessary {Z : Type} {M : Str Z} (h : RelModels M) (σ : Val Z) :
    Admissible (fun a => M.sat σ (F a)) (fun a => M.sat σ (D a)) :=
  ⟨fun _ p => sound h (Whole.d1 p) σ,
    fun a => sound h (Whole.flat_to_segmented a) σ,Segmented.atAssignment h σ⟩

theorem traces (X Y : Fm → Prop) :
    (∃ (Z : Type) (_ : Nonempty Z) (M : Str Z), RelModels M ∧ IsTrace M F X ∧ IsTrace M D Y) ↔
      Admissible X Y := by
  refine ⟨?_,realize⟩
  rintro ⟨_,⟨z⟩,M,h,p,q⟩
  let σ : Val _ := fun _ => z
  have fx : (fun a => M.sat σ (F a)) = X := funext fun a => propext (p a σ)
  have dy : (fun a => M.sat σ (D a)) = Y := funext fun a => propext (q a σ)
  rw [← fx,← dy]
  exact necessary h σ

theorem flat_traces (X : Fm → Prop) :
    (∃ (Z : Type) (_ : Nonempty Z) (M : Str Z), RelModels M ∧ IsTrace M F X) ↔
      ∀ a, Proves S a → X a := by
  constructor
  · rintro ⟨_,⟨z⟩,M,h,p⟩ a d
    exact (p a _).mp (sound h (Whole.d1 d) (fun _ => z))
  intro e
  obtain ⟨Z,h,M,u,r,_⟩ := realize (X := X) (Y := fun _ => True) ⟨e,by simp,all_closed⟩
  exact ⟨Z,h,M,u,r⟩

end
end Rank.Joint


import Bridge.BindParts
import Bridge.NameProject
import Bridge.CertProject

/-! # All guarded-name premises follow from the finite set of answers -/
namespace SIT.Sharp.Recast.Node.Bind
variable [View]
open FragDef Words Build Names FragLengthGraph
open Projection (Tool)
open CertTape (Projected)
noncomputable section
variable {m : World} {B x y a b p q w v : m.R.Word}
    {i j : Nat} {ρ : Nat → m.R.Word} {t : Tree} {d : Nat} {W : List Nat} {u : Data p d W}
    {P₀ : Tool W} {js : List Nat}

theorem Piece.run (h : Piece P₀ u B j w) (hq : ValidPrefix q)
    (hn : Answers u jobList task B q) :
    ValidPrefix (q ⋄ w) ∧ ∀ x y, Need B j x y → Projected u x (q ⋄ w) := by
  rcases h with ⟨x,y,need,v,name,rfl⟩ | ⟨no,rfl⟩
  · have ok := CertTape.Local.project_args P₀ hq x v name
      (need.zero hn).left (need.comparisons hn)
    refine ⟨ok.1,?_⟩
    intro a b h
    cases (need.unique h).1
    exact ok.2
  · rw [rightId]
    exact ⟨hq,fun _ _ z => (no ⟨_,_,z⟩).elim⟩

theorem Pieces.run (h : Pieces P₀ u B js w) (hq : ValidPrefix q)
    (hn : Answers u jobList task B q) :
    ValidPrefix (q ⋄ w) ∧ ∀ j ∈ js, ∀ x y, Need B j x y → Projected u x (q ⋄ w) := by
  induction js generalizing q w with
  | nil =>
    rw [show w = m.stream.empty from h,rightId]
    exact ⟨hq,by simp⟩
  | cons j js ih =>
    obtain ⟨a,b,f,g,rfl⟩ := h
    obtain ⟨ok,proj⟩ := f.run hq hn
    have rest := ih g ok (Answers.stable ((Pref.refl _).extend _) hn)
    rw [← assoc]
    refine ⟨rest.1,?_⟩
    intro i hi x y need
    rcases List.mem_cons.mp hi with rfl|hi
    · intro v hv k hk h
      exact m.stream.member_left (proj _ _ need hv k hk h)
    exact rest.2 _ hi _ _ need

theorem Project.run (h : Project P₀ u B w) (_hb : Mark.retained lengthF p d B)
    (hq : ValidPrefix q) (hn : Answers u jobList task B q) :
    ValidPrefix (q ⋄ w) ∧ ReadyNames u B (q ⋄ w) := by
  have ok := Pieces.run h hq hn
  refine ⟨ok.1,?_⟩
  intro t ρ a first
  have val := (First.matches first).2.1
  have needed (j) (hj : j ∈ 0 :: t.used) : Need B j (ρ j) (ρ 0) :=
    ⟨t,ρ,a,first,hj,rfl,rfl⟩
  constructor
  · intro j hj v name
    have inside : j ∈ [0,1,2] := by
      obtain ⟨i,hi,h⟩ := List.mem_flatMap.mp (job (First.mem first) hj (i:=0) (by decide))
      obtain ⟨_,_,eq⟩ := List.mem_map.mp h
      exact (Prod.mk.inj eq).1 ▸ hi
    apply ok.2 j inside _ _ (needed j hj) name Field.active (by decide)
    rcases List.mem_cons.mp hj with rfl|hj
    · exact val.1
    exact val.active hj
  · intro j hj ne v z hv hz
    have r := (needed j (List.mem_cons_of_mem _ hj)).zero hn
    exact m.stream.member_left (r.apart hv hz (val.2 j hj ne).2)

end
end SIT.Sharp.Recast.Node.Bind

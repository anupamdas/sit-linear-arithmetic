import Bridge.BindJobs
import Bridge.NameShort

/-! # Projecting the actual three guard input positions -/
namespace SIT.Sharp.Recast.Node.Bind
variable [View]
open FragDef Words Build Names FragLengthGraph
open Projection (Tool)
noncomputable section
variable {m : World} {Γ : Ctx m.D} {B x y a b p q w v : m.R.Word}
    {i j : Nat} {ρ : Nat → m.R.Word} {t : Tree} {d : Nat} {W : List Nat} {u : Data p d W}
    {P₀ : Tool W} {js : List Nat}

theorem Need.small (h : Need B j x y) : m.O.le (m.h.size x) (m.h.size B) := by
  obtain ⟨_,_,_,f,e,rfl,_⟩ := h
  exact Slots.size_le_of_occurs ((First.matches f).1.1 j e)

theorem Need.answered (h : Need B j x y) (g : Answers u jobList task B q)
    (hi : i ∈ [0,1,2,3,4]) : Answered u (x,against x y i) q := by
  have jobOK : (j,i) ∈ jobList := by
    obtain ⟨_,_,_,f,e,_⟩ := h
    exact job (First.mem f) e hi
  exact g _ jobOK _ (.inl ⟨_,_,h,rfl⟩)

theorem Need.zero (h : Need B j x y) (g : Answers u jobList task B q) :
    Answered u (x,y) q := by
  simpa only [against,if_pos rfl] using h.answered (i:=0) g (by simp)

theorem Need.comparisons (h : Need B j x y) (g : Answers u jobList task B q)
    (i) (hi : i ∈ [1,2,3,4])
    (le : m.O.le (m.h.size (m.R.word (varWord i))) (m.h.size x)) :
    Answered u (x,m.R.word (varWord i)) q := by
  have ne : i ≠ 0 := fun e => (by decide : 0 ∉ ([1,2,3,4] : List Nat)) (e ▸ hi)
  simpa only [against,if_neg ne,if_pos le] using h.answered g (List.mem_cons_of_mem 0 hi)

def Piece (P₀ : Tool W) (u : Data p d W) (B : m.R.Word) (j : Nat) (w : m.R.Word) :=
  (∃ x y, Need B j x y ∧ ∃ v, u.name x (wrappedWord W v) ∧ w = P₀.project x v) ∨
    ((¬ ∃ x y, Need B j x y) ∧ w = m.stream.empty)

theorem Piece.exist (P₀ : Tool W) (u : Data p d W)
    (hb : Mark.retained lengthF p d B) (j : Nat) : ∃ w, Piece P₀ u B j w := by
  by_cases yes : ∃ x y, Need B j x y
  · obtain ⟨x,y,h⟩ := yes
    have le := m.R.trans h.small (m.R.trans (Slots.size_le_of_occurs (Mark.retained_inside hb))
      (size_bound p))
    obtain ⟨v,i,a,b,g⟩ := Names.Graph.total u.names W (h.valid 0).left le u.nameBound
    obtain ⟨v',g'⟩ := Names.Raw.total u.names W b
    exact ⟨_,.inl ⟨x,y,h,v',⟨i,a,b,g'⟩,rfl⟩⟩
  exact ⟨_,.inr ⟨yes,rfl⟩⟩

theorem Piece.single (h : Piece P₀ u B j w) (g : Piece P₀ u B j v) : w=v := by
  rcases h with ⟨x,y,h,a,ha,rfl⟩|⟨n,rfl⟩ <;> rcases g with ⟨b,c,g,z,hz,rfl⟩|⟨k,rfl⟩
  · cases (h.unique g).1
    cases (show a=z from m.stream.leftCancel (Names.Graph.unique u.names ha hz))
    rfl
  · exact (k ⟨_,_,h⟩).elim
  · exact (n ⟨_,_,g⟩).elim
  · rfl

def Pieces (P₀ : Tool W) (u : Data p d W) (B : m.R.Word) : List Nat → m.R.Word → Prop
  | [], w => w = m.stream.empty
  | j::js, w => ∃ a b, Piece P₀ u B j a ∧ Pieces P₀ u B js b ∧ w = a ⋄ b

def Project (P₀ : Tool W) (u : Data p d W) (B w : m.R.Word) :=
  Pieces P₀ u B [0,1,2] w

theorem Pieces.exist (P₀ : Tool W) (u : Data p d W)
    (hb : Mark.retained lengthF p d B) (js : List Nat) : ∃ w, Pieces P₀ u B js w := by
  induction js with
  | nil => exact ⟨_,rfl⟩
  | cons j js ih =>
    obtain ⟨x,h⟩ := Piece.exist P₀ u hb j
    obtain ⟨y,g⟩ := ih
    exact ⟨_,x,y,h,g,rfl⟩

theorem Pieces.single (h : Pieces P₀ u B js w) (g : Pieces P₀ u B js v) : w=v := by
  induction js generalizing w v with
  | nil => exact Eq.trans h (Eq.symm g)
  | cons j js ih =>
    obtain ⟨a,b,f,k,rfl⟩ := h
    obtain ⟨c,z,e,r,rfl⟩ := g
    rw [f.single e,ih k r]

theorem Project.exist (P₀ : Tool W) (u : Data p d W) (hb : Mark.retained lengthF p d B) :
    ∃ w, Project P₀ u B w :=
  Pieces.exist P₀ u hb _

theorem Project.single (h : Project P₀ u B w) (g : Project P₀ u B v) : w=v :=
  Pieces.single h g

end
end SIT.Sharp.Recast.Node.Bind

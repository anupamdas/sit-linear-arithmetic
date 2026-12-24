import SIT.LocalWord
import SIT.Extrema

namespace SIT.Local
open Semantics

variable (m : Param.Model) (p a : m.R.Word)

def vals : Val m.D
  | 2 => m.R.emb 0
  | 3 => m.R.emb 1
  | 4 => m.R.emb 2
  | 5 => m.R.emb 15
  | 6 => m.R.emb 16
  | 7 => m.R.emb 13
  | 8 => p.scale
  | 9 => p.raw
  | 10 => a.scale
  | 11 => a.raw
  | _ => m.R.emb 0

def frame : Ctx m where
  X := m.D
  names := List.range 12
  sat σ x := ∀ i ∈ List.range 12, σ i = set (vals m p a) 0 x i
  localize h e := fun i hi => (e i hi).trans (h i hi)

theorem frame.const : Constants (frame m p a) :=
  ⟨⟨2,by simp [frame],by decide,fun _ _ h => h 2 (by decide)⟩,
   ⟨3,by simp [frame],by decide,fun _ _ h => h 3 (by decide)⟩,
   ⟨4,by simp [frame],by decide,fun _ _ h => h 4 (by decide)⟩,
   ⟨5,by simp [frame],by decide,fun _ _ h => h 5 (by decide)⟩,
   ⟨6,by simp [frame],by decide,fun _ _ h => h 6 (by decide)⟩,
   ⟨7,by simp [frame],by decide,fun _ _ h => h 7 (by decide)⟩⟩

theorem frame.first : WNum (frame m p a) (fun _ => p) :=
  ⟨⟨8,by simp [frame],by decide,fun _ _ h => h 8 (by decide)⟩,
   ⟨9,by simp [frame],by decide,fun _ _ h => h 9 (by decide)⟩⟩

theorem frame.second : WNum (frame m p a) (fun _ => a) :=
  ⟨⟨10,by simp [frame],by decide,fun _ _ h => h 10 (by decide)⟩,
   ⟨11,by simp [frame],by decide,fun _ _ h => h 11 (by decide)⟩⟩

theorem frame.index : Num (frame m p a) id :=
  ⟨0,by simp [frame],by decide,fun _ _ h => h 0 (by decide)⟩

variable {m p a} {P : m.D → Prop}

theorem frame.least (h : Pred (frame m p a) P) (ex : ∃ i, P i) :
    ∃ y, P y ∧ ∀ i, P i → m.M.le y i := by
  obtain ⟨b,hb,hf,_,t⟩ := h
  exact m.R.least_witness m.ind (vals m p a) b hb hf (fun x => t _ x (fun _ _ => rfl)) ex

theorem frame.greatest (h : Pred (frame m p a) P) (ex : ∃ i, P i)
    (b : m.D) (ub : ∀ i, P i → m.M.le i b) :
    ∃ y, P y ∧ ∀ i, P i → m.M.le i y := by
  obtain ⟨f,hb,hf,_,t⟩ := h
  exact m.R.greatest_witness m.ind (vals m p a) f hb hf (fun x => t _ x (fun _ _ => rfl)) ex b ub

end SIT.Local

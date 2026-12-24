import Bridge.Minimum

/-!
# Simultaneous depth by compactness
-/
namespace SIT.Sharp.Recast
open Semantics Form Words FragBuss
open _root_.Blocks (B B_wf Proves S T PInduction Reads PindAx RelModels)
noncomputable section

theorem Outside.models (m : Outside) : RelModels m.M :=
  (Blocks.models_iff m.h m.hl).mpr m.poly

theorem jointly (P : Nat → Fm) (w : ∀ i, (P i).WF)
    (d : ∀ (m : Outside) i j, i ≤ j → m.M.Valid (P j) → m.M.Valid (P i))
    (each : ∀ i, ∃ m : Outside, m.M.Valid (P i)) :
    ∃ m : Outside, ∀ i, m.M.Valid (P i) := by
  let Φ (a : Fm) := PindAx a ∨ ∃ i, P i=a
  have valid : ∀ a, Φ a → a.WF := by
    rintro _ (h|⟨i,rfl⟩)
    · exact h.wf
    exact w i
  have bounds : ∀ l, Blocks.Compact.Part Φ l →
      ∃ i, ∀ (m : Outside) j, i ≤ j → m.M.Valid (P j) → m.M.Models l := by
    intro l
    induction l with
    | nil => exact fun _ => ⟨0,fun _ _ _ _ _ e => by cases e⟩
    | cons a l ih =>
      intro h
      obtain ⟨k,hk⟩ := ih (fun _ e => h _ (List.mem_cons_of_mem _ e))
      obtain ⟨i,hi⟩ : ∃ i, ∀ m : Outside, m.M.Valid (P i) → m.M.Valid a := by
        rcases h a (by simp) with b | ⟨i,rfl⟩
        · exact ⟨0,fun m _ => m.models.instances _ b⟩
        exact ⟨i,fun _ u => u⟩
      refine ⟨max k i,?_⟩
      intro m j e p a ha
      rcases List.mem_cons.mp ha with rfl|b
      · exact hi m (d m i j (Nat.max_le.mp e).2 p)
      exact hk m j (Nat.max_le.mp e).1 p a b
  have fin : ∀ l, Blocks.Compact.Part Φ l →
      ∃ (D : Type) (_ : Nonempty D) (M : Str D),
        M.Models (l ++ Blocks.base) ∧ FragCalc.Induction Blocks.noInd M := by
    intro l h
    obtain ⟨i,k⟩ := bounds l h
    obtain ⟨m,p⟩ := each i
    exact ⟨m.D,⟨m.O.zero⟩,m.M,fun a u => (List.mem_append.mp u).elim
      (k m i (Nat.le_refl _) p a) (m.models.fixed a),fun _ e => by contradiction⟩
  obtain ⟨D,_,M,h,_,g⟩ := Blocks.Compact.compactness Blocks.base_good valid fin
  obtain ⟨R,rfl,b,l,p⟩ := Blocks.expansion.mp (show RelModels M from ⟨h,fun a u => g a (.inl u)⟩)
  exact ⟨⟨⟨D,R,b,l⟩,p⟩,fun i => g _ (.inr ⟨i,rfl⟩)⟩

variable {t : SIT.Graph.Test} {f : Formula}

theorem Direct.joint (e : Direct t) (n : Blocks.Necessitation t)
    (r : Reads f t.check) (b : f.bounded = true) :
    ∃ (m : Outside) (p : m.D), (∀ i, (m.I i).mem p) ∧ m.Matrix f bot p := by
  let P (i : Nat) := B (stages t (i+1)) bot
  have d (m : Outside) (i j : Nat) (h : i ≤ j) (z : m.M.Valid (P j)) : m.M.Valid (P i) := by
    intro σ
    obtain ⟨p,u,k⟩ := (m.reading r b _ _ σ).mp (z σ)
    exact (m.reading r b _ _ σ).mpr ⟨p,m.shrink (Nat.succ_le_succ h) u,k⟩
  obtain ⟨m,h⟩ := jointly P (fun _ => B_wf _ _) d (fun i => (e.modal n i).refutation)
  have u (i : Nat) : ∃ p, (m.down.I i).mem p ∧ m.down.Matrix f bot p := by
    obtain ⟨p,hp,w⟩ := (m.reading r b _ _ _).mp (h i (fun _ => m.O.zero))
    let v : m.down.D := ⟨p,m.shrink (Nat.succ_le_succ (Nat.zero_le i)) hp⟩
    exact ⟨v,(m.depth i v).mpr hp,(m.transfer b _ v).mpr w⟩
  obtain ⟨p,_,v⟩ := u 0
  obtain ⟨q,k,min⟩ := m.min b bot ⟨p,v⟩
  refine ⟨m,q.val,?_,(m.transfer b bot q).mp k⟩
  intro i
  obtain ⟨s,hs,y⟩ := u i
  exact m.subset i ((m.depth i q).mp ((m.down.I i).initial hs (min _ y)))

end
end SIT.Sharp.Recast


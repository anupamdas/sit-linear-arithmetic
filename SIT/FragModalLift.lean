import SIT.FragModalScript
import SIT.FragPosRows

/-!
# Binding a template to a table of nonstandard bodies

An equality to the printed output is tested by cutting the proposed
output. Each occurrence of a hole is therefore bounded by the output
word, with no separate global bound on the function filling holes.
Only positive graphs are used. A checked table supplies such a graph
by uniqueness of its keys. The fallback on a missing key is irrelevant
at every retained word.
-/
namespace SIT.FragDef
open FragBuss Semantics FragModal Words
variable {D : Type} {R : Ops D} {i : Nat} {H : R.Models i}
    {Γ Δ : Ctx D} {ρ : Δ.X → Γ.X}
    {a b : WFn H Γ}

/-- A positive graph, with no total growth estimate required. -/
structure WGraph (H : R.Models i) (Γ : Ctx D) (a : WFn H Γ) : Prop where
  test : ∀ {Δ : Ctx D} {ρ : Δ.X → Γ.X}, Ext Δ Γ ρ → ∀ {b : WFn H Δ},
    WNum H Δ b → Sig R Δ (fun x => a (ρ x) = b x)

theorem WNum.graph (ha : WNum H Γ a) : WGraph H Γ a :=
  ⟨fun {_ _} e {_} hb => ((ha.lift e).eq hb).yes⟩

theorem WGraph.lift (ha : WGraph H Γ a) (e : Ext Δ Γ ρ) : WGraph H Δ (fun x => a (ρ x)) :=
  ⟨fun {_ _} g => ha.test (e.comp g)⟩

theorem WGraph.eq (ha : WGraph H Γ a) (hb : WNum H Γ b) :
    Sig R Γ (fun x => a x = b x) := ha.test (ρ := id) ⟨Nat.le_refl _,fun h => h⟩ hb

theorem WGraph.cat (ha : WGraph H Γ a) (hb : WGraph H Γ b) (hi : 1 ≤ i) :
    WGraph H Γ (fun x => FragWord.Word.cat (H.ind.weak hi) (a x) (b x)) := by
  constructor
  intro Δ ρ e w hw
  refine (hw.someCut hi (F := fun x u v => a (ρ x) = u ∧ b (ρ x) = v) ?_).congr ?_
  · intro Θ τ g u v hu hv
    exact (ha.test (e.comp g) hu).and (hb.test (e.comp g) hv)
  intro x
  exact ⟨fun ⟨_,_,eq,rfl,rfl⟩ => eq.symm,fun eq => ⟨_,_,eq.symm,rfl,rfl⟩⟩

variable {P : Type} {f : Γ.X → P → H.ring.Word}
theorem WGraph.print (hi : 1 ≤ i)
    (hf : ∀ a, WGraph H Γ (fun x => f x a)) (A : Form P) :
    WGraph H Γ (fun x => Model.print (m := H.toGraphModel) (positive hi) (f x) A) := by
  induction A with
  | hole a _ => exact hf a
  | atom a => exact (WNum.word H Γ (atomWord a)).graph
  | neg _ h => exact (WNum.word H Γ [.neg]).graph.cat h hi
  | imp _ _ a b => exact (WNum.word H Γ [.imp]).graph.cat (a.cat b hi) hi
  | iff _ _ a b => exact (WNum.word H Γ [.iff]).graph.cat (a.cat b hi) hi
  | all i _ h =>
    exact (WNum.word H Γ [.all]).graph.cat ((WNum.word H Γ (varWord i)).graph.cat h hi) hi
  | bd i j _ h =>
    exact (WNum.word H Γ [.bd]).graph.cat ((WNum.word H Γ (varWord i)).graph.cat
      ((WNum.word H Γ (varWord j)).graph.cat h hi) hi) hi

theorem WGraph.rows (hi : 1 ≤ i)
    (hf : ∀ a, WGraph H Γ (fun x => f x a)) (as : List (Form P)) :
    WGraph H Γ (fun x => Model.rows (m := H.toGraphModel) (positive hi) (f x) as) := by
  induction as with
  | nil => exact (WNum.empty H Γ).graph
  | cons a as ih => exact ((WGraph.print hi hf a).cat (WNum.sep H Γ).graph hi).cat ih hi

end SIT.FragDef

namespace SIT.FragModal.Replay
open FragBuss FragDef
variable {D : Type} {R : Ops D} {i : Nat} {H : R.Models i}
    {Γ : Ctx D} {P : Type}

theorem LiftSig.print (hi : 1 ≤ i) {f : H.ring.Word → P → H.ring.Word}
    (hf : ∀ j, LiftSig H Γ (fun a => f a j)) (A : Form P) :
    LiftSig H Γ (fun a => Model.print (m := H.toGraphModel) (positive hi) (f a) A) := by
  intro Δ ρ e a b ha hb
  have g (j) : WGraph H Δ (fun x => f (a x) j) :=
    ⟨fun {_ _} k {_} hw => hf j (e.comp k) (ha.lift k) hw⟩
  exact (WGraph.print hi (f := fun x => f (a x)) g A).eq hb

section Lookup
variable {W : Type} (S : Lines.Stream W)

noncomputable def value (t a : W) : W := by
  classical
  exact if e : ∃ b, S.lookup t a b then Classical.choose e else S.empty

theorem value_of_lookup {t a b : W} (uniq : S.uniqueKeys t) (h : S.lookup t a b) :
    value S t a = b := by
  have ex := Exists.intro (p := fun y => S.lookup t a y) b h
  rw [value,dif_pos ex]
  obtain ⟨r,hr⟩ := Classical.choose_spec ex
  obtain ⟨s,hs⟩ := h
  exact (uniq r s _ _ _ hr hs).2

theorem value_eq {t a b : W} (uniq : S.uniqueKeys t) :
    value S t a = b ↔ S.lookup t a b ∨ (¬∃ z, S.lookup t a z) ∧ S.empty = b := by
  by_cases ex : ∃ z, S.lookup t a z
  · obtain ⟨z,hz⟩ := ex
    constructor
    · intro e
      exact Or.inl (((value_of_lookup S uniq hz).symm.trans e) ▸ hz)
    · exact fun h => value_of_lookup S uniq (h.resolve_right (fun k => k.1 ⟨_,hz⟩))
  · rw [value,dif_neg ex]
    exact ⟨fun e => Or.inr ⟨ex,e⟩,fun h => (h.resolve_left (fun k => ex ⟨_,k⟩)).2⟩

end Lookup

theorem LiftSig.table (hi : 1 ≤ i) {t : H.ring.Word}
    (ht : WNum H Γ (fun _ => t)) (uniq : (stream H hi).uniqueKeys t) :
    LiftSig H Γ (value (stream H hi) t) := by
  intro Δ ρ e a b ha hb
  exact (((ht.lift e).lookup ha hb hi).yes.or
    (((ht.lift e).hasLookup ha hi).no.and ((WNum.empty H Δ).eq hb).yes)).congr
    (fun _ => (value_eq (stream H hi) uniq).symm)

theorem LiftSig.tablePrint (hi : 1 ≤ i) {t : H.ring.Word}
    (ht : WNum H Γ (fun _ => t)) (uniq : (stream H hi).uniqueKeys t) (A : Form P) :
    LiftSig H Γ (fun a => Model.print (m := H.toGraphModel) (positive hi)
      (fun _ => value (stream H hi) t a) A) :=
  LiftSig.print hi (f := fun a _ => value (stream H hi) t a)
    (fun _ => LiftSig.table hi ht uniq) A

end SIT.FragModal.Replay

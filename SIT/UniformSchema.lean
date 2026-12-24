import SIT.ModelSchema
import SIT.UniformPatterns
import SIT.UniformLines

/-!
# Uniform bounded definition of all the axiom tests

The syntax inputs are precisely the word tests for formulas, names and
induction matrices. They can also be supplied on a common bounded domain,
for example all words of scale at most the scale of the input proof.
-/
namespace SIT.ModelSchema
open Words UniformB
open Param (Model Ctx Ext Proj WFun Fun)

variable {Γ Δ : Ctx} {r : Proj Δ Γ}
    {g : ∀ m, Γ.X m → Syntax m} {s : ∀ m, Syntax m} {n : Fun Γ}

theorem Bounded.ax (h : Bounded Γ g) {f : WFun Γ} (hf : WNum Γ f) :
    Pred Γ (fun m x => (g m x).ax (f m x)) :=
  Query.bounded (ρ := fun _ m _ => m.R.word []) h hf (fun _ => h.k.empty) axioms

theorem Bounded.axWithin
    (h : Bounded Γ (fun m x => (s m).cap (n m x))) (hn : Num Γ n)
    (e : Ext Δ Γ r) {f : WFun Δ} (hf : WNum Δ f) :
    Pred Δ (fun m x => m.M.le (f m x).scale (n m (r m x)) ∧ (s m).ax (f m x)) :=
  ((hf.scale.le (hn.lift e)).and ((h.lift e).ax hf)).congr
    fun m x => and_congr_right fun hw =>
      Query.cap (s m) (w := f m x) hw (fun _ => m.R.word []) axioms

theorem Bounded.defined (h : Bounded Γ (fun m _ => s m))
    (hi : WNum Γ (fun m _ => m.R.word [.imp]))
    (ha : WNum Γ (fun m _ => m.R.word [.all])) :
    UniformB.Defined Γ (fun m => (s m).labels) where
  k := h.k
  impTag := hi
  allTag := ha
  form := h.form
  ax := fun {_ _} e {_} hw => (h.lift e).ax hw
  name := h.name

end SIT.ModelSchema

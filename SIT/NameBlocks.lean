import SIT.NameCompare
import SIT.NameLiteral
import SIT.VarCert
import SIT.NodeEquationProof

/-!
# Name premises in instantiated axiom and constructor templates

At the leaf of a fixed frame the printed input is a wrapped description.
Each estimate charges the containing formula, whose scale bounds each
variable it explicitly contains.
-/
namespace SIT.NameBlocks
open Form Words Scan Stable OrdinaryH WordReplay
open NodeEquation (print_pass)
open NameDescriptions (headers Describes)
open NameTemplates (Proof Separation)
open Param (Model)
variable {m : Model} {q a v w x y : m.R.Word} {W : List Nat} {P : Type}
    {n : m.D} {D E : Nat}

theorem available (h : Proof (power m v.scale D) x)
    (le : m.M.le v.scale (ModelMark.weight m a)) (d : D ≤ E) :
    Available (labels m) E q a x := by
  obtain ⟨p,hp,t⟩ := (h.mono (power_le_power v d)).mono (power_mono le E)
  exact Available.proof t hp

theorem split (h : Separation W D)
    {f : P → m.R.Word} {i j : P}
    (hx : Describes W n v (m.R.word (headers W) ⋄ f i))
    (hy : Describes W n w (m.R.word (headers W) ⋄ f j))
    (ne : v ≠ w)
    (lv : m.M.le v.scale (ModelMark.weight m a))
    (lw : m.M.le w.scale (ModelMark.weight m a)) (d : D ≤ E) :
    Available (labels m) E q a (print f
      ((all 0 (imp (hole i 0) (neg (hole j 0)))).subst (pass W 0))) := by
  rw [subst,subst,subst,subst,subst,print,print,print,print_pass,print_pass]
  have g := h (u := a ⋄ (m.R.stream m.ind).sep) hx hy ne lv lw
  exact available g (m.R.refl _) d

theorem print_leaf (f : P → m.R.Word) (i : P) (F : Fm) (W : List Nat) :
    print f ((NodeCert.cert F (hole i)).subst (pass W 0)) =
      NodeCert.line F (m.R.word (headers W) ⋄ f i) := by
  have e : (NodeCert.cert F (hole i)).subst (pass W 0) =
      NodeCert.cert F ((fol P).atVar 0 (pass W 0 i 0)) := by
    simp only [NodeCert.cert,conj,ex,Form.eq,subst,subst_embed]
    rfl
  rw [e,NodeCert.line_print,print_pass]

theorem typed (h : VarCert.Case W D) {s : NodeCert.Mode}
    {f : P → m.R.Word} {i : P}
    (hx : Describes W n v (m.R.word (headers W) ⋄ f i))
    (ht : NodeCert.Named s m v) (lv : m.M.le v.scale (ModelMark.weight m a)) (d : D ≤ E) :
    Available (labels m) E q a (print f
      ((NodeCert.cert (NodeCert.varTest s) (hole i)).subst (pass W 0))) := by
  rw [print_leaf]
  exact available (h hx _ ht) lv d

theorem literal (hw : 0 ∉ W) (k : Nat) :
    ∃ D, ∀ {m : Model} {q a : m.R.Word} {n : m.D} {E : Nat} {f : P → m.R.Word} {i : P},
    Describes W n (m.R.word (varWord k)) (m.R.word (headers W) ⋄ f i) →
    m.M.le (m.R.word (varWord k)).scale (ModelMark.weight m a) → D ≤ E →
    Available (labels m) E q a (print f
      ((all 0 (imp (hole i 0) (Numeral.num 0 (pack (varWord k))).embed)).subst (pass W 0))) := by
  obtain ⟨D,hD⟩ := NameTemplates.literal hw k
  refine ⟨D,?_⟩
  intro m q a n E f i hx lv d
  rw [subst,subst,subst,subst_embed,print,print,print_pass,print_embed]
  have g := hD hx
  rw [NameTemplates.nameLiteral,print,print,print,print_embed] at g
  exact available g lv d

end SIT.NameBlocks

import SIT.NodeInvert
import SIT.NodeTruth
import SIT.NameProof

/-!
# Constant certificates for the default replacement

The default is a fixed equation. Its description is unique and has
all three positive types in every model of relational arithmetic.
-/
namespace SIT.NodeCert
open Form Semantics Scan Words OrdinaryH WordReplay
open Scan.Grammar (counts)
open Param (Model)
variable {m : Model} {W : List Nat} {a q : m.R.Word}

theorem typed_default (s : Mode) (m : Model) :
    Typed s m (m.R.word (word (Form.eq 0 0))) :=
  of_laws (counts.form_word _) (MatrixScan.Laws.default _) (fun _ => trivial) (fun _ => trivial)

noncomputable def fallbackCert (W : List Nat) (s : Mode) : Fm :=
  cert (test s) ((fol Empty).atVar 0 (NodeLayout.desc W (Form.eq 0 0)).embed)

theorem fallback_proof (hW : 0 ∉ W) (s : Mode) :
    Provable Arithmetic.base (fallbackCert W s) := by
  have hd := NodeLayout.desc_word hW (Form.eq 0 0)
  refine Canon.complete (raw_cert_wf (formulaClass s) ((Aux.wf_embed _).mpr hd.1)) ?_
  intro D nd M hb hi σ
  let m : Model := ⟨D,M,ringOps hb,hi⟩
  let U : Empty → m.D → Prop := fun i => nomatch i
  apply (Aux.sat_embed m.M U σ _).mp
  rw [embed_empty]
  have he (τ : Val m.D) : Aux.sat m.M U τ
      (NodeLayout.desc W (Form.eq 0 0)).embed ↔ τ 0 = (m.R.word (word (Form.eq 0 0))).code :=
    (Aux.sat_embed m.M U τ _).trans (hd.2 m τ)
  exact (sat_cert_node (formulaClass s) m U σ he).mpr
    ⟨_,typed_default s m,fun _ => Iff.rfl⟩

theorem fallback_word (m : Model) (W : List Nat) (s : Mode) :
    m.R.word (word (fallbackCert W s)) =
      line (test s) (m.R.word (word (NodeLayout.desc W (Form.eq 0 0)))) := by
  let f : Empty → m.R.Word := fun i => nomatch i
  rw [← Stable.print_embed f,embed_empty,fallbackCert,line_print,Stable.print_embed]

theorem fallback_mode (hW : 0 ∉ W) (s : Mode) :
    ∃ C, ∀ {m : Model} {a q : m.R.Word}, Good (labels m) q →
      Emits (labels m) C q a (line (test s) (m.R.word (word (NodeLayout.desc W (Form.eq 0 0))))) := by
  obtain ⟨C,h⟩ := NameTemplates.Proof.fixed (fallback_proof hW s)
  refine ⟨C,?_⟩
  intro m a q hg
  obtain ⟨r,hr,e⟩ := h m
  rw [fallback_word] at e
  exact Emits.proof hg e (m.R.trans hr (power_mono
    (Inside.right a (m.R.stream m.ind).sep).le _))

def Fallback (W : List Nat) (C : Nat) :=
  ∀ {m : Model} {a q : m.R.Word} {F : Fm}, Good (labels m) q → Selected a F →
    Emits (labels m) C q a (line F (m.R.word (word (NodeLayout.desc W (Form.eq 0 0)))))

theorem fallback_rate (hW : 0 ∉ W) : ∃ C, Fallback W C := by
  obtain ⟨C,h⟩ := fallback_mode hW .plain
  obtain ⟨D,g⟩ := fallback_mode hW .bounded
  obtain ⟨E,j⟩ := fallback_mode hW .absent
  refine ⟨C+D+E,?_⟩
  rintro m a q _ hq (rfl|⟨_,rfl⟩|⟨_,rfl⟩)
  · exact (h hq).raise (by omega)
  · exact (g hq).raise (by omega)
  · exact (j hq).raise (by omega)

end SIT.NodeCert

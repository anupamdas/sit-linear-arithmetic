import SIT.NameProof

/-!
# Fixed numeral certificates for the induction axiom

Two names in the induction frame have fixed indices. For each fixed
index the description table gives a literal standard word. A fixed
ordinary proof identifies its value with the numeral for that name.
-/
namespace SIT.NameTemplates
open Semantics Stable Form Scan NameDescriptions Words
open Param (Model)
variable {W : List Nat} {m : Model}

noncomputable def nameLiteral (i : Nat) (v : m.R.Word) :=
  print (fun _ : Unit => v) (all 0 (imp (hole () 0) (Numeral.num 0 (pack (varWord i))).embed))

noncomputable def literalStatement (W : List Nat) (i : Nat) : Fm :=
  all 0 (imp (desc W (Names.encode i)) (Numeral.num 0 (pack (varWord i))))

theorem literal_provable (hw : 0 ∉ W) (i : Nat) :
    Provable Arithmetic.base (literalStatement W i) := by
  refine Canon.complete ⟨desc_wf _ _,Numeral.wf ..⟩ ?_
  intro D nd M hb hi σ
  let m : Model := ⟨D,M,ringOps hb,hi⟩
  change m.M.sat σ (literalStatement W i)
  simp only [literalStatement,Str.sat,sat_desc m hw,Names.index_encode,m.R.toStandard.num_iff]
  exact fun _ h => h

theorem literal_word (m : Model) (W : List Nat) (i : Nat) :
    nameLiteral i (m.R.word (word (desc W (Names.encode i)))) =
      m.R.word (word (literalStatement W i)) := by
  rw [nameLiteral,literalStatement,print,print,print,print_embed]
  symm
  rw [word,literal_cons,literal_append,word,literal_cons m .imp,literal_append]

theorem literal (hw : 0 ∉ W) (i : Nat) :
    ∃ D, ∀ {m : Model} {n : m.D} {v : m.R.Word},
      Describes W n (m.R.word (varWord i)) v →
      Proof (power m (m.R.word (varWord i)).scale D) (nameLiteral i v) := by
  obtain ⟨D,hD⟩ := Proof.fixed (literal_provable hw i)
  refine ⟨D,?_⟩
  intro m n v h
  rw [h.standard i,literal_word]
  exact (hD m).mono (power_mono (RingOps.Word.var_name m.ind m.R i).scale_bound _)

end SIT.NameTemplates

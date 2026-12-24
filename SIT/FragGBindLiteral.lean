import SIT.FragGBindInputs
import SIT.FragNodeEquationProof
import SIT.FragNodeBasicProof

/-! # Ordinary fixed proofs for literal pieces of guarded instructions -/
namespace SIT.FragNode.GBind
open Words Form Semantics FragLengthGraph FragPositive FragBuss FragNode.Names
open FragModal FragModal.Model FragModal.Replay FragPresentation
open FragName.Templates (wrap)
noncomputable section

variable {i : Nat} {W : List Nat}

def statement (B : Fm) (s : List Tok) : Fm := all 0 (imp B (Numeral.num 0 (pack s)))

theorem fixed_proof {B : Fm} {s : List Tok} (hi : 1 ≤ i) (h : Describes B s) :
    (T i).Proves (statement B s) := by
  refine (proves_iff (A := statement B s) (T i) ⟨h.1,Numeral.wf ..⟩).mpr ?_
  intro m σ v hv
  obtain ⟨R,H,e⟩ := expansion FragU.cleanLength hi m
  let n : FragTable.Model := ⟨_,R,H⟩
  rw [← e] at hv ⊢
  change n.M.sat (set σ 0 v) (Numeral.num 0 (pack s))
  rw [n.R.toStandard.num_iff,← n.R.word_code]
  exact (h.2 n _).mp hv

private theorem literal_word {D : Type} {R : Ops D} (H : R.Models i) (hi : 1 ≤ i)
    {f : P → H.ring.Word} {k : P} {B : Fm} {s : List Tok}
    (h : wrap (m := bundle H hi) (hp hi) W (f k) = H.ring.word (word B)) :
    print (m := bundle H hi) (hp hi) f ((literal k s).subst (pass W 0)) =
      H.ring.word (word (statement B s)) := by
  simp only [literal,subst,subst_embed,print,print_embed,FragNodeEquation.print_pass (hp hi)]
  unfold wrap at h
  rw [h]
  symm
  change (bundle H hi).R.word (word (statement B s)) = _
  rw [statement,word,literal_cons (hp hi),literal_append (hp hi),
    word,literal_cons (hp hi) .imp,literal_append (hp hi)]
  rfl

def HasLiteral (hi : 1 ≤ i) (W : List Nat) (k : P) (B : Fm) (s : List Tok) (E : Nat) :=
  ∀ {D : Type} {R : Ops D} (H : R.Models i) {a q : H.ring.Word} {f : P → H.ring.Word},
    wrap (m := bundle H hi) (hp hi) W (f k) = H.ring.word (word B) →
    Available (m := bundle H hi) (hp hi) (table H hi) E q a
      (print (m := bundle H hi) (hp hi) f ((literal k s).subst (pass W 0)))

theorem literal_rate {B : Fm} {s : List Tok} (hi : 1 ≤ i) (W : List Nat) (k : P)
    (h : Describes B s) : ∃ E, HasLiteral hi W k B s E := by
  obtain ⟨E,e⟩ := Binary.fixed_emit hi (fixed_proof hi h)
  refine ⟨E,?_⟩
  intro D R H a q f z
  rw [literal_word H hi z]
  exact fun _ _ g => e H g

theorem HasLiteral.raise {hi : 1 ≤ i} {k : P} {B : Fm} {s : List Tok} {C E : Nat}
    (h : HasLiteral hi W k B s C) (le : C ≤ E) : HasLiteral hi W k B s E := by
  intro D R H a q f z u e g
  exact (h H (f := f) z u e g).raise le

theorem literals (hi : 1 ≤ i) (hw : 0 ∉ W) (l : List Nat) :
    ∃ E, ∀ {D : Type} {R : Ops D} (H : R.Models i) {a q : H.ring.Word} {f : P → H.ring.Word},
      (∀ j ∈ l, wrap (m := bundle H hi) (hp hi) W (f (key (.lit j))) = H.ring.word (word (ref W j)) →
        Available (m := bundle H hi) (hp hi) (table H hi) E q a
          (print (m := bundle H hi) (hp hi) f ((literal (key (.lit j)) (varWord j)).subst (pass W 0)))) ∧
      (wrap (m := bundle H hi) (hp hi) W (f (key (.fixed lengthF))) = H.ring.word (word (desc W lengthF)) →
        Available (m := bundle H hi) (hp hi) (table H hi) E q a
          (print (m := bundle H hi) (hp hi) f ((literal (key (.fixed lengthF)) (word lengthF)).subst (pass W 0)))) := by
  have names (xs : List Nat) :
      ∃ E, ∀ j ∈ xs, HasLiteral hi W (key (.lit j)) (ref W j) (varWord j) E := by
    induction xs with
    | nil => exact ⟨0,by simp⟩
    | cons j js ih =>
      obtain ⟨n,h⟩ := ih
      obtain ⟨k,g⟩ := literal_rate hi W (key (.lit j)) (describes_ref hw j)
      refine ⟨max n k,?_⟩
      intro y hy
      rcases List.mem_cons.mp hy with rfl|hy
      · exact g.raise (Nat.le_max_right ..)
      · exact HasLiteral.raise (h y hy) (Nat.le_max_left ..)
  obtain ⟨n,h⟩ := names l
  obtain ⟨k,g⟩ := literal_rate hi W (key (.fixed lengthF)) (desc_word hw lengthF)
  refine ⟨max n k,?_⟩
  intro D R H a q f
  exact ⟨fun j hj => HasLiteral.raise (h j hj) (Nat.le_max_left ..) H (f := f),
    g.raise (Nat.le_max_right ..) H (f := f)⟩

end
end SIT.FragNode.GBind

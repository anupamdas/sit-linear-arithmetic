import SIT.FragModalReplayInd

/-!
# Internal polynomial bound for chronological replay

This result discharges the induction hypothesis of the replay construction.
The remaining inputs are local templates, an initial certificate proof, and
the terminal implication. The exponent includes the whole latter proof
twice, since the final literal line is no longer than that proof.
-/
namespace SIT.FragModal.Replay
open FragBuss Semantics FragDef
variable {T : Theory} {m : Model T} {pos : T.Positive}
    {L : Lines.Labels m.R.Word} {f : m.R.Word → m.R.Word}
    {a B s p w : m.R.Word} {C k j : Nat}

theorem weight_bound (hw : (m.stream pos).accept L w (arrow pos L a B)) :
    m.M.le (weight m B) w.scale := by
  obtain ⟨r,_,e⟩ := hw.2.2
  rw [e]
  have le := FragWord.Word.right_le_cat_scale (R := m.R) (m.weak pos)
  exact m.R.mul_le_mul_right _ (m.R.trans (le a B) (m.R.trans (le L.impTag _) (le r _)))

def exponent (k C j : Nat) := k + (C + C) + (j + j) + 1

/-- Convert a scale budget into a bound on the entire sentinel code. -/
theorem code_bound {v : m.R.Word} (d : Nat)
    (hv : m.M.le v.scale (power m.R p.scale d)) :
    m.M.le v.code (power m.R (m.R.addFn p.code (m.R.emb 2)) (d+1)) := by
  have le := m.R.trans p.scale_le_code (m.R.le_add_right _ (m.R.emb 2))
  have h := m.R.le_of_lt v.code_lt_twice
  rw [← m.R.two_mul,m.R.mul_comm] at h
  exact m.R.trans h (m.R.mul_le_mul
    (m.R.trans hv (power_mono (R := m.R) le d)) (m.R.le_add_left _ _))

theorem poly_of_induct (library : Templates pos L f C p s)
    (source : (m.stream pos).accept L p a) (initial : Good pos L s)
    (bs : m.M.le s.scale (power m.R p.scale k))
    (hw : (m.stream pos).accept L w (arrow pos L (f a) B))
    (bw : m.M.le w.scale (power m.R p.scale j))
    (form : L.form B) (clean : (m.stream pos).clean B)
    (ind : ∀ r, Induct m (Stage pos L f (C+C) p s r)) :
    ∃ q : m.R.Word, m.M.le q.code
      (power m.R (m.R.addFn p.code (m.R.emb 2)) (exponent k C j)) ∧
      (m.stream pos).accept L q B := by
  obtain ⟨r,hr,e⟩ := source.2.2
  obtain ⟨q,hq,bq⟩ := bounded library source initial hr e (ind r) hw form clean
  refine ⟨q,code_bound _ (m.R.trans bq ?_),hq⟩
  rw [power_add,power_add m.R p.scale k,power_add m.R p.scale j]
  exact m.R.mul_le_mul (m.R.mul_le_mul bs (m.R.refl _))
    (m.R.mul_le_mul bw (m.R.trans (weight_bound hw) bw))

section Functional
variable {D : Type} {R : Ops D} {i : Nat}
    {H : R.Models i} {Γ : Ctx D}
    {base : R.graphs.Models T.axioms} {schema : FragCalc.Induction T.allowed R.graphs}
    {L : Lines.Labels H.ring.Word} {f : H.ring.Word → H.ring.Word}
    {s p w a B : H.ring.Word}

local notation "μ" => Model.ofBuss (T := T) H base schema

theorem chronological (hi : 1 ≤ i) (hl : LabelSig H Γ L) (hf : LiftSig H Γ f)
    {σ : Val D} {x : Γ.X} (hx : Γ.sat σ x)
    (library : Templates (m := μ) pos L f C p s)
    (source : (stream H hi).accept L p a) (initial : Good (m := μ) pos L s)
    {r : H.ring.Word} (hr : (stream H hi).breakAt r) (he : p = (stream H hi).push r a) :
    ∃ u, Good (m := μ) pos L u ∧ (stream H hi).member u (f a) ∧
      R.le u.scale (limit (m := μ) (C+C) s p) :=
  terminal library source initial hr he (stage_induct (scans H hi) hl hf hx p s r _)

/-- A first-level chronological pass, also for nonstandard input words. -/
theorem poly (hi : 1 ≤ i) (hl : LabelSig H Γ L) (hf : LiftSig H Γ f)
    {σ : Val D} {x : Γ.X} (hx : Γ.sat σ x)
    (library : Templates (m := μ) pos L f C p s)
    (source : (stream H hi).accept L p a) (initial : Good (m := μ) pos L s)
    (bs : R.le s.scale (power H.ring p.scale k))
    (hw : (stream H hi).accept L w (arrow (m := μ) pos L (f a) B))
    (bw : R.le w.scale (power H.ring p.scale j))
    (form : L.form B) (clean : (stream H hi).clean B) :
    ∃ q : H.ring.Word, R.le q.code
      (power H.ring (H.ring.addFn p.code (H.ring.emb 2)) (exponent k C j)) ∧
      (stream H hi).accept L q B :=
  poly_of_induct library source initial bs hw bw form clean
    (fun r => stage_induct (scans H hi) hl hf hx p s r _)

end Functional
end SIT.FragModal.Replay

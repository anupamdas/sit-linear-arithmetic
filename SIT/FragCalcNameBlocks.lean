import SIT.FragCalcNameLiteral

/-!
# Name premises for the fragment template library

The raw body graph is functional and has both positive and negative
first-level definitions on every model word. A single standard exponent
covers every name certificate and every comparison, charged to any
source word containing the name or names. The `Available` conclusions
feed directly into ordinary Hilbert implication-chain discharge.
-/
namespace SIT.FragName.Templates
open Semantics FragModal FragModal.Model FragModal.Replay FragCheck.Pattern

variable {T : Theory} {m : Model T} {g : Syntax m} {hp : T.Positive}
    {v w x y t q a : m.R.Word} {W : List Nat} {J K : Nat}

/-- The output word is the body before the fixed prefix. -/
def Describes (hp : T.Positive) (g : Syntax m) (W : List Nat) (v x : m.R.Word) :=
  ∃ t : m.R.Word, m.M.le t.scale (power m.R v.scale (storage W)) ∧ Trace hp g W t ∧
    (m.stream hp).lookup t v x

theorem Describes.out (h : Describes hp g W v x) :
    v.isName ∧ Ok hp g x ∧ m.M.le x.scale (power m.R v.scale (budget W)) := by
  obtain ⟨_,_,tr,hx⟩ := h
  obtain ⟨hv,ok,le,_⟩ := tr.out hx
  exact ⟨hv,ok,le⟩

theorem Describes.literal {j : Nat} (h : Describes hp g W (m.R.word (Words.varWord j)) x) :
    wrap hp W x = m.R.word (Words.word (desc W (Names.encode j))) := by
  obtain ⟨_,_,tr,hx⟩ := h
  exact tr.standard j hx

theorem Proof.available (h : Proof hp g (power m.R v.scale J) x)
    (le : m.M.le v.scale (FragModal.Replay.weight m a)) (d : J ≤ K) :
    Available hp (g.labels hp) K q a x := by
  obtain ⟨_,bound,p⟩ := (h.mono (power_le_power v d)).mono (power_mono le K)
  exact Available.proof p bound

theorem Proof.available_pair (h : Proof hp g (power m.R (m.R.mulFn v.scale w.scale) J) x)
    (lv : m.M.le v.scale (FragModal.Replay.weight m a)) (lw : m.M.le w.scale (FragModal.Replay.weight m a)) (d : J+J ≤ K) :
    Available hp (g.labels hp) K q a x := by
  have le := power_mono (R := m.R) (m.R.mul_le_mul lv lw) J
  rw [power_mul_dist m.R (FragModal.Replay.weight m a),← power_add] at le
  obtain ⟨_,bound,p⟩ := (h.mono le).mono
    (power_le_power ((m.stream hp).cat a (m.stream hp).sep) d)
  exact Available.proof p bound

end SIT.FragName.Templates

namespace SIT.FragName.Templates
open FragDef Semantics FragModal FragModal.Replay FragBuss FragCheck.Pattern
variable {D : Type} {R : Ops D} {i : Nat} {H : R.Models i} {Γ : Ctx D}
    {T : Theory} {baseAx : R.graphs.Models T.axioms} {schemaAx : FragCalc.Induction T.allowed R.graphs}
    {pos : T.Positive} {g : Syntax (Model.ofBuss (T := T) H baseAx schemaAx)} {v w x y a q : H.ring.Word} (hi : 1 ≤ i)
    {σ : Val D} {u : Γ.X} {W : List Nat} {J K : Nat}

include hi in
theorem describes_sig (W : List Nat) (hl : LabelSig H Γ (g.labels pos))
    {v x : WFn H Γ} (hv : WNum H Γ v) (hx : WNum H Γ x) :
    Sig R Γ (fun j => Describes pos g W (v j) (x j)) := by
  unfold Describes
  apply (hv.scale.power H (storage W)).exWord H hi
  intro Δ s e t ht
  exact (trace_sig hi W (hl.lift e) ht).and (ht.lookup (hv.lift e) (hx.lift e) hi).yes

include hi in
theorem total (W : List Nat) (c : Closed pos g)
    (hl : LabelSig H Γ (g.labels pos)) (hu : Γ.sat σ u) (hv : v.isName) :
    ∃ x, Describes pos g W v x := by
  obtain ⟨t,le,tr,_,x,hx⟩ := build hi W c hl hu v hv
  exact ⟨x,t,le,tr,hx⟩

include hi in
theorem Describes.unique (hu : Γ.sat σ u)
    (h : Describes pos g W v x) (k : Describes pos g W v y) : x = y := by
  obtain ⟨_,_,tr,hx⟩ := h
  obtain ⟨_,_,ts,hy⟩ := k
  exact Templates.unique hi hu tr ts hx hy

include hi in
/-- Complements are witnessed by the different, unique output. We
    never universally quantify over possible traces. -/
theorem describes_def (W : List Nat) (c : Closed pos g)
    (hl : LabelSig H Γ (g.labels pos)) (hu : Γ.sat σ u)
    {v x : WFn H Γ} (hv : WNum H Γ v) (hx : WNum H Γ x) :
    Both R Γ (fun j => Describes pos g W (v j) (x j)) := by
  refine ⟨describes_sig hi W hl hv hx,?_⟩
  have other : Sig R Γ (fun j => ∃ y : H.ring.Word,
      R.le y.scale (power H.ring (v j).scale (budget W)) ∧
      Describes pos g W (v j) y ∧ x j ≠ y) := by
    apply (hv.scale.power H (budget W)).exWord H hi
    intro Δ s e y hy
    exact (describes_sig hi W (hl.lift e) (hv.lift e) hy).and ((hx.lift e).eq hy).no
  refine (hv.isName.no.or other).congr ?_
  intro j
  constructor
  · rintro (bad | ⟨y,_,h,ne⟩) d
    · exact bad d.out.1
    · exact ne (d.unique hi hu h)
  · intro h
    by_cases hn : (v j).isName
    · obtain ⟨y,hy⟩ := total hi W c hl hu hn
      exact Or.inr ⟨y,hy.out.2.2,hy,fun e => h (e.symm ▸ hy)⟩
    exact Or.inl hn

theorem Certificates.available (cert : Certificates pos i hi W J) (c : Closed pos g)
    (hl : LabelSig H Γ (g.labels pos)) (hu : Γ.sat σ u)
    (h : Describes pos g W v x) {z : Bool}
    (hz : IsZero (m := (Model.ofBuss (T := T) H baseAx schemaAx)) v z)
    (lv : R.le v.scale (FragModal.Replay.weight (Model.ofBuss (T := T) H baseAx schemaAx) a)) (d : J ≤ K) :
    Available pos (g.labels pos) K q a
      (line (m := (Model.ofBuss (T := T) H baseAx schemaAx)) pos z (wrap (m := (Model.ofBuss (T := T) H baseAx schemaAx)) pos W x)) := by
  obtain ⟨_,_,tr,hx⟩ := h
  exact (cert c hl hu tr hx hz).available lv d

theorem Separation.available (sep : Separation pos i hi W J) (c : Closed pos g)
    (hl : LabelSig H Γ (g.labels pos)) (hu : Γ.sat σ u)
    (h : Describes pos g W v x) (k : Describes pos g W w y)
    (ne : v ≠ w) (lv : R.le v.scale (FragModal.Replay.weight (Model.ofBuss (T := T) H baseAx schemaAx) a))
    (lw : R.le w.scale (FragModal.Replay.weight (Model.ofBuss (T := T) H baseAx schemaAx) a)) (d : J+J ≤ K) :
    Available pos (g.labels pos) K q a
      (apartLine (m := (Model.ofBuss (T := T) H baseAx schemaAx)) pos
        (wrap (m := (Model.ofBuss (T := T) H baseAx schemaAx)) pos W x)
        (wrap (m := (Model.ofBuss (T := T) H baseAx schemaAx)) pos W y)) := by
  obtain ⟨_,_,tr,hx⟩ := h
  obtain ⟨_,_,ts,hy⟩ := k
  exact (sep c hl hu tr ts hx hy ne).available_pair lv lw d

/-- All four template families share a prefix and the two costs are
    chosen before the model, the unary names, or the input proof. -/
theorem blocks (pos : T.Positive) :
    ∃ xs : List Nat, ∀ W, 0 ∉ W → (∀ j ∈ xs, j ≠ 0 → j ∈ W) →
      ∃ C E, Certificates pos i hi W C ∧ Separation pos i hi W E := by
  obtain ⟨xs,h⟩ := library pos
  refine ⟨xs,?_⟩
  intro W hW hw
  obtain ⟨C,hC⟩ := certificates (pos := pos) hi hW (h W hW hw)
  obtain ⟨E,hE⟩ := separation (pos := pos) hi hW (h W hW hw)
  exact ⟨C,E,hC,hE⟩

end SIT.FragName.Templates

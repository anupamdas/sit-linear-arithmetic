import SIT.ScanCuts
import SIT.WordInduction

/-! A length-halving transducer with one bit of carry. The output symbol encodes
both the next input bit (high) and the outgoing carry (low). -/
namespace SIT.Scan
open Semantics.RingOps
open Param (Model)
variable {m : Model} {a b c d p q u v x y z f g : m.R.Word}

abbrev Test := ∀ m : Model, m.R.Word → Prop
def high : Test := fun m d => m.M.le (m.R.emb 2) d.raw
def oddDigit (d : m.R.Word) := d.raw = m.R.emb 1 ∨ m.R.addFn (m.R.emb 1) (m.R.emb 2) = d.raw
def carry (p : m.R.Word) := ∃ u d, p = u ⋄ d ∧ One d ∧ oddDigit d

theorem carry_empty : ¬carry (m.R.stream m.ind).empty := by
  rintro ⟨_,_,h,hd,_⟩
  exact hd.ne ((m.R.stream m.ind).unit h.symm).2

theorem carry_snoc (p : m.R.Word) (hd : One d) : carry (p ⋄ d) ↔ oddDigit d := by
  constructor
  · rintro ⟨u,e,h,he,ho⟩; rw [(end_unique h hd he).2]; exact ho
  exact fun ho => ⟨_,_,rfl,hd,ho⟩

def output (m : Model) (i : Nat) := m.R.word
  [match i with | 0 => .tick | 1 => .v | 2 => .eq | _ => .zero]

theorem one_output (i : Nat) : One (output m i) := by
  unfold output; split <;> rfl

theorem clean_output (i : Nat) : (m.R.stream m.ind).clean (output m i) := by
  unfold output; split <;> apply m.R.token_clean m.ind <;> decide

open Classical in
noncomputable def bit (P : Prop) : Nat := if P then 1 else 0
theorem bit_cases (P : Prop) : bit P = 0 ∨ bit P = 1 := by
  unfold bit; split <;> simp

noncomputable def emit (H : Test) (p a b : m.R.Word) :=
  output m (bit (carry p) + bit (H m a) + bit (H m b))

def Pref (p x : m.R.Word) := ∃ u, x = p ⋄ u
theorem Pref.refl (x : m.R.Word) : Pref x x :=
  ⟨_,(rightId x).symm⟩
theorem Pref.le (h : Pref p x) : m.M.le p.scale x.scale := by
  obtain ⟨u,rfl⟩ := h; exact Word.left_le_cat_scale m.ind _ _
theorem Pref.extend (h : Pref p x) (y : m.R.Word) : Pref p (x ⋄ y) := by
  obtain ⟨u,rfl⟩ := h; exact ⟨_,assoc ..⟩
theorem Pref.restrict (h : Pref p (x ⋄ y)) (e : m.M.le p.scale x.scale) : Pref p x := by
  obtain ⟨u,h⟩ := h
  obtain ⟨v,hv,_⟩ := Word.compare_le m.ind h.symm e
  exact ⟨v,hv⟩
theorem Pref.eq (h : Pref p x) (e : p.scale = x.scale) : p = x := by
  obtain ⟨u,h⟩ := h
  exact (Word.same_cut m.ind (h.symm.trans (rightId x).symm) e).1

def sq (x : m.R.Word) := m.R.mulFn x.scale x.scale
def Even (H : Test) (x y : m.R.Word) : Prop :=
  sq y = x.scale ∧
  ∀ q, Pref q y → ∀ p d, q = p ⋄ d → One d →
    ∀ g, Pref g x → sq q = g.scale →
      ∀ u b, g = u ⋄ b → One b → ∀ f a, u = f ⋄ a → One a → d = emit H p a b

variable {H : Test}

theorem even_nil (H : Test) (m : Model) :
    Even H (m.R.stream m.ind).empty (m.R.stream m.ind).empty := by
  refine ⟨m.R.one_mul _,?_⟩
  rintro q ⟨u,hu⟩ p d rfl hd
  exact (At.no_empty
    (show At (m.R.stream m.ind).empty p d from ⟨hd,u,hu.trans (assoc ..)⟩)).elim
end SIT.Scan

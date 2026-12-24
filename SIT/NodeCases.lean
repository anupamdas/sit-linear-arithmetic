import SIT.NodeFallback
import SIT.NodeProof
import SIT.CertPass

/-!
# Dispatching a typed row to its actual arity

All arguments and descriptions come from the local node of the row.
The selected certificate fixes the same mode at all child positions.
-/
namespace SIT.NodeCert
open Semantics Scan Words OrdinaryH WordReplay NodeLayout
open Scan.Grammar (counts slots formTags Args)
open Param (Model)
open BodyPass.Layout (input_kind parts_single)

def Handler1 (W : List Nat) (C : Nat) :=
  ∀ {m : Model} {n : m.D} {k : Nat} {p t q a u : m.R.Word} {s : Mode} {d : Tok} {i : Bool},
    Allowed s d → slots d = [i] →
    (m.R.stream m.ind).checked ((typedSpec W k).row m n p) t →
    Good (labels m) q → Certified t q →
    (layout W).input counts m n t i a u → (kind s i).check m a →
    Emits (labels m) C q (m.R.word [d] ⋄ a)
      (line (test s) (m.R.word ((layout W).header d) ⋄ m.R.word ((layout W).pre d 0) ⋄ u))

def Handler2 (W : List Nat) (C : Nat) :=
  ∀ {m : Model} {n : m.D} {k : Nat} {p t q a b u v : m.R.Word} {s : Mode} {d : Tok} {i j : Bool},
    Allowed s d → slots d = [i,j] →
    (m.R.stream m.ind).checked ((typedSpec W k).row m n p) t →
    Good (labels m) q → Certified t q →
    (layout W).input counts m n t i a u → (kind s i).check m a →
    (layout W).input counts m n t j b v → (kind s j).check m b →
    Emits (labels m) C q (m.R.word [d] ⋄ a ⋄ b)
      (line (test s) (m.R.word ((layout W).header d) ⋄ m.R.word ((layout W).pre d 1) ⋄
        u ⋄ m.R.word ((layout W).pre d 0) ⋄ v))

def Handler3 (W : List Nat) (C : Nat) :=
  ∀ {m : Model} {n : m.D} {k : Nat} {p t q a b c u v w : m.R.Word} {s : Mode} {d : Tok}
    {i j l : Bool}, Allowed s d → slots d = [i,j,l] →
    (m.R.stream m.ind).checked ((typedSpec W k).row m n p) t →
    Good (labels m) q → Certified t q →
    (layout W).input counts m n t i a u → (kind s i).check m a →
    (layout W).input counts m n t j b v → (kind s j).check m b →
    (layout W).input counts m n t l c w → (kind s l).check m c →
    (s = .bounded → d = .bd → a ≠ b) →
    Emits (labels m) C q (m.R.word [d] ⋄ a ⋄ b ⋄ c)
      (line (test s) (m.R.word ((layout W).header d) ⋄ m.R.word ((layout W).pre d 2) ⋄
        u ⋄ m.R.word ((layout W).pre d 1) ⋄ v ⋄ m.R.word ((layout W).pre d 0) ⋄ w))

variable {W : List Nat} {C D : Nat}

private theorem parts_args {m : Model} {n : m.D} {d : Tok} {t x y : m.R.Word} {bs : List Bool}
    (h : (layout W).parts counts m n t d bs x y) : Args (counts.form m) bs x := by
  induction bs generalizing x y with
  | nil => exact h.1
  | cons i bs ih =>
    obtain ⟨a,b,e,_,_,_,ha,hb⟩ := h
    exact ⟨a,b,e,input_kind ha,ih hb⟩

private theorem cases_slots {d : Tok} (h : d ∈ formTags) :
    (∃ i, slots d = [i]) ∨ (∃ i j, slots d = [i,j]) ∨ (∃ i j l, slots d = [i,j,l]) := by
  cases d <;> simp [slots,formTags] at h ⊢

theorem by_handlers (h₀ : Fallback W D) (h₁ : Handler1 W C)
    (h₂ : Handler2 W C) (h₃ : Handler3 W C)
    (k : Nat) (m : Model) (n : m.D) (p : m.R.Word) : EmitOne W k (C+D) m n p := by
  intro x t q y _ ht row hg cert F sel
  have rule : (layout W).rule counts m n t k p x y := row.1.1
  rcases rule with ⟨_,node⟩ | ⟨_,rfl⟩
  case inr => exact (h₀ hg sel).raise (Nat.le_add_left _ _)
  obtain ⟨d,hd,z,r,rfl,rfl,h⟩ := node
  have hf : counts.form m (m.R.word [d] ⋄ z) :=
    Scan.Grammar.Tallies.form_iff.mpr ⟨d,hd,z,rfl,parts_args h⟩
  obtain ⟨s,ty,rfl⟩ := (selected_iff hf).mp sel
  apply Emits.raise (C := C) _ (Nat.le_add_right _ _)
  rcases cases_slots hd with ⟨i,e⟩ | ⟨i,j,e⟩ | ⟨i,j,l,e⟩
  · rw [e] at h
    obtain ⟨u,hu,rfl⟩ := parts_single h
    have ok : Allowed s d := ⟨hd,by rintro _ rfl; simp [slots] at e⟩
    exact h₁ ok e ht hg cert hu (ty.inv1 e (input_kind hu))
  · rw [e] at h
    obtain ⟨a,b,rfl,u,r,rfl,hu,h⟩ := h
    obtain ⟨v,hv,rfl⟩ := parts_single h
    obtain ⟨ha,hb,ok⟩ := ty.inv2 e (input_kind hu) (input_kind hv)
    exact h₂ (s := s) ⟨hd,ok⟩ e ht hg cert hu ha hv hb
  · rw [e] at h
    obtain ⟨a,b,rfl,u,r,rfl,hu,h⟩ := h
    obtain ⟨b,c,rfl,v,r,rfl,hv,h⟩ := h
    obtain ⟨w,hw,rfl⟩ := parts_single h
    have ok : Allowed s d := ⟨hd,by rintro _ rfl; simp [slots] at e⟩
    obtain ⟨ha,hb,hc,ne⟩ := ty.inv3 e (input_kind hu) (input_kind hv) (input_kind hw)
    exact h₃ ok e ht hg cert hu ha hv hb hw hc ne

end SIT.NodeCert

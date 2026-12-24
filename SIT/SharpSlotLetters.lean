import SIT.SharpIndexed
import SIT.SharpWordDef

/-!
# From word-valued raw slots to literal queue records

The token relation uses four-bit digits, leaving 16 free as a delimiter.
A raw key need only be functional at its own slot. Equality between
different slots is derived from digit extensionality.
-/
namespace SIT.Sharp
open FragDef Semantics

theorem WordDef.digit {m : World} {Γ : Ctx m.D} {w : WFn m.h Γ}
    {i d : Fn Γ} (hw : WordDef m Γ w) (hi : Num m.O Γ i) (hd : Num m.O Γ d) :
    Pred m.O Γ (fun x => Digit m (w x).raw (i x) (d x)) := by
  have four := Num.emb m.h Γ 4
  have sixteen := Num.emb m.h Γ 16
  have eq := Num.rmul m.h hi four
  have h : Pred m.O Γ (fun x => m.R.LT (d x) (m.R.emb 16) ∧
      ∀ s, m.O.le s (m.O.len (m.R.emb 16)) → m.R.LT s (m.R.emb 4) →
        (Bit m.O (w x).raw (m.R.addFn (offset m (i x)) s) ↔ Bit m.O (d x) s)) := by
    apply (sixteen.leS hd).neg.and
    apply sixteen.sharpAll
    intro Δ r e s hs
    exact ((four.lift e).leS hs).neg.imp
      ((hw.bit e (Num.radd m.h (eq.lift e) hs)).iff (Bit.definable (hd.lift e) hs))
  refine h.congr ?_
  intro x
  rw [digit_bits]
  refine and_congr_right (fun _ => ⟨fun t s lt => t s ?_ lt,fun t s _ => t s⟩)
  change m.O.graphs.le _ (m.h.lenOps.len (m.R.emb 16))
  rw [(jump16 m.h).2]
  exact m.R.trans (m.R.le_of_lt lt) (m.R.le_add_right ..)

namespace Slots
variable {m : World} {z n i j a d p s t q : m.D} {B C : m.R.Word}
    {Key : m.D → m.R.Word → Prop}

def lengths (m : World) (Key : m.D → m.R.Word → Prop) (i a : m.D) :=
  ∃ B, Key i B ∧ m.h.size B = a

def letters (m : World) (Key : m.D → m.R.Word → Prop) (i j d : m.D) :=
  ∃ B, Key i B ∧ Digit m B.raw j d

variable (single : ∀ {i B C}, Key i B → Key i C → B=C)
include single

theorem lengths_iff (h : Key i B) : lengths m Key i a ↔ m.h.size B = a := by
  constructor
  · rintro ⟨C,k,e⟩
    exact single k h ▸ e
  · exact fun e => ⟨_,h,e⟩

theorem letters_iff (h : Key i B) : letters m Key i j d ↔ Digit m B.raw j d := by
  constructor
  · rintro ⟨C,k,e⟩
    exact single k h ▸ e
  · exact fun e => ⟨_,h,e⟩

omit single in
theorem alphabet (h : letters m Key i j d) : m.R.LT d (m.R.emb 16) := by
  obtain ⟨_,_,e⟩ := h
  exact e.small

omit single in
theorem raw (cap : m.O.le (m.R.emb 16) (m.O.len z))
    (single : ∀ {i B C}, Key i B → Key i C → B=C)
    (small : ∀ {i a}, lengths m Key i a → m.O.le i (m.O.len z) ∧ m.O.le a (m.O.len z))
    (room : ∀ {i a j}, lengths m Key i a → m.O.le j a → ¬m.O.le n (m.O.add i j))
    (disjoint : ∀ {i a j b k d}, lengths m Key i a → lengths m Key j b → m.O.le k a →
      m.O.le d b → m.O.add i k = m.O.add j d → i=j ∧ a=b ∧ k=d) :
    Queue.RawSource m.O z (m.R.emb 16) n (lengths m Key) (letters m Key) := by
  refine ⟨small,room,disjoint,?_,?_⟩
  · rintro i a j ⟨B,key,_⟩ _
    obtain ⟨d,dig,lt⟩ := digit_exists m B.raw j
    exact ⟨_,m.R.trans (m.R.le_of_lt lt) cap,⟨_,key,dig⟩,
      fun e => lt (by rw [e]; exact m.R.refl _)⟩
  · rintro i a j d e ⟨B,key,_⟩ _ h g
    exact ((letters_iff (Key := Key) single key).mp h).unique ((letters_iff (Key := Key) single key).mp g)

theorem same_iff (src : Queue.RawSource m.O z (m.R.emb 16) n (lengths m Key) (letters m Key))
    (hi : Key i B) (hj : Key j C) (len : m.h.size B = m.h.size C) :
    Queue.Same m.O z (letters m Key) (m.h.size B) i j ↔ B = C := by
  rw [src.same_iff m.h ⟨B,hi,rfl⟩ ⟨C,hj,len.symm⟩]
  constructor
  · intro h
    apply digit_ext len
    intro k lt d f
    obtain ⟨e,u,v⟩ := h k lt
    have left := (letters_iff (Key := Key) single hi).mp u
    exact left.unique f ▸ (letters_iff (Key := Key) single hj).mp v
  · rintro rfl k _
    obtain ⟨d,h,_⟩ := digit_exists m B.raw k
    exact ⟨d,⟨_,hi,h⟩,⟨_,hj,h⟩⟩

variable {W : Queue.Test m.D}
    (h : Queue.Indexed m.O z (m.R.emb 16) n (lengths m Key) (letters m Key) W)

include h in
theorem pinned (hi : Key i B) (hj : Key j B) (hs : ¬m.O.le (m.O.succ n) s)
    (ht : ¬m.O.le (m.O.succ n) t)
    (u : Queue.Record m.O z (m.R.emb 16) (letters m Key) W i (m.h.size B) p s)
    (v : Queue.Record m.O z (m.R.emb 16) (letters m Key) W j (m.h.size B) q t) :
    p=q ∧ s=t :=
  h.same ⟨B,hi,rfl⟩ hs ht u v ((same_iff (Key := Key) single h.raw hi hj rfl).mpr rfl)

include h in
theorem word_unique (hi : Key i B) (hj : Key j C)
    (u : Queue.Record m.O z (m.R.emb 16) (letters m Key) W i (m.h.size B) p s)
    (v : Queue.Record m.O z (m.R.emb 16) (letters m Key) W j (m.h.size C) q s) :
    B = C := by
  have start := u.1.unique m.h v.1
  subst q
  have len : m.h.size B = m.h.size C := by
    have e := u.2.2.1.trans v.2.2.1.symm
    rw [m.h.discrete.add_comm p,m.h.discrete.add_comm p] at e
    exact m.h.discrete.add_cancel e
  rw [← len] at v
  exact (same_iff (Key := Key) single h.raw hi hj len).mp
    (h.equal m.h ⟨B,hi,rfl⟩ ⟨C,hj,len.symm⟩ u v)

end Slots
end SIT.Sharp

import SIT.SharpNameAccess
import SIT.SharpNameBuild
import Bridge.NameProof

/-!
# Canonical name descriptions for the interpreted arithmetic

The literal headers use the interpreted digit relation. Their
different lengths enter the bit reader by two local counts. The old
positive-level proof of the corresponding object-language implications
is replaced by NameProof.library in the polynomial-induction theory.
-/
namespace SIT.Sharp.Recast.Names
variable [View]
export Sharp.Names (Index Flag)
open Sharp.Names (split Layout)
open FragBuss FragDef Semantics Words QNames
noncomputable section
variable {m : World} {z b r i j a : m.D} {u v w x : m.R.Word} {d : Bool}
  {Γ : Ctx m.D} {Z B P I : Fn Γ} {V : WFn m.h Γ} {W : List Nat}

def layout (W : List Nat) : Layout :=
  ⟨headPart W,word (QNames.base W)⟩

variable (g : Budget.Block m.h (m.O.len z) b r)
include g

theorem advance (le : m.O.le (m.O.len j) b) (hu : Index m u i) (hv : Index m v j)
    (hd : RingOps.Word.digitName d u v) (pos : v ≠ m.R.word [.v])
    (prev : (layout W).Prints m z b r i w) :
    (layout W).Prints m z b r j (m.R.word (headPart W d) ⋄ w) := by
  obtain ⟨e,h⟩ := split (m:=m) ((hu.digit_iff hv).mp hd)
  exact Layout.Prints.digit g (fun h0 => pos (hv.zero_iff.mpr h0)) le h
    (by rw [e]; exact prev)

theorem literal (W : List Nat) (n : Nat) (le : m.O.le (m.O.len (m.R.emb n)) b) :
    (layout W).Prints m z b r (m.R.emb n)
      (m.R.word (word (desc W (SIT.Names.encode n)))) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases ne : n = 0
    · subst n
      rw [SIT.Names.encode_zero,m.h.emb_zero]
      exact Layout.Prints.start g (layout W)
    have hl := m.h.len_mono ((m.R.le (n/2) n).mpr (Nat.div_le_self ..))
    have d := FragWord.Word.digitName.standard m.ind m.R (SIT.Names.low n) (n/2)
    rw [SIT.Names.low_value,show 2*(n/2)+n%2 = n by omega] at d
    have pos : m.R.word (varWord n) ≠ m.R.word [.v] := by
      intro e
      have h := congrArg List.length (m.R.word_inj e)
      simp [varLen] at h
      exact ne h
    rw [SIT.Names.encode,if_neg ne,desc,word_step,FragWord.word_append m.R m.ind]
    exact advance g le (Sharp.Names.Index.standard m _) (Sharp.Names.Index.standard m _) d pos
      (ih (n/2) (by omega) (m.h.discrete.trans hl le))

theorem literal_eq (W : List Nat) (n : Nat) (le : m.O.le (m.O.len (m.R.emb n)) b)
    (h : (layout W).Prints m z b r (m.R.emb n) w) :
    w = m.R.word (word (desc W (SIT.Names.encode n))) :=
  h.unique g le (literal g W n le)

theorem bound (le : m.O.le (m.O.len i) b) (idx : Index m u i)
    (h : (layout W).Prints m z b r i w) :
    m.O.le (m.h.size w) (m.R.mulFn (m.R.emb (layout W).rate) (m.h.size u)) := by
  rw [idx.size]
  exact m.R.trans (h.1.bound g le) (m.R.mul_le_mul_left _
    ((m.h.discrete.add_le ..).mp (len_le m.h _)))

end
end SIT.Sharp.Recast.Names

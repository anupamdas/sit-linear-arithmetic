import SIT.SharpNameBuild
import SIT.SharpNameProof

/-!
# Canonical ordinary name descriptions for T0

The exact old literal headers and initial formula are used. Their
different lengths enter the bit reader by two local counts. The old
positive-level proof of the corresponding object-language implications
is replaced by NameProof.library at level zero.
-/
namespace SIT.Sharp.Names
open FragBuss FragDef Semantics Words FragName.Templates
noncomputable section
variable {m : World} {z b r i j a : m.D} {u v w x : m.R.Word} {d : Bool}
  {Γ : Ctx m.D} {Z B P I : Fn Γ} {V : WFn m.h Γ} {W : List Nat}

def layout (W : List Nat) : Layout :=
  ⟨headPart W,word (FragName.Templates.base W)⟩

theorem split (e : i=twice m.O d j) :
    m.O.half i = j ∧ (d=true ↔ Bit m.O i m.O.zero) := by
  have h : j=m.O.half i := by
    apply (m.h.half_iff ..).mpr
    cases d
    · exact Or.inl e.symm
    · exact Or.inr e.symm
  refine ⟨h.symm,?_⟩
  unfold Bit
  rw [m.h.toBasic.msp_zero,m.h.toBasic.msp_succ,m.h.toBasic.msp_zero,← h]
  cases d with
  | true => exact iff_of_true rfl e
  | false =>
    have ne : i ≠ m.O.succ (m.O.add j j) := fun bad => m.h.discrete.succ_gt _
      (by rw [← bad,show i=m.O.add j j from e]; exact m.h.discrete.refl _)
    exact iff_of_false (by decide) ne

def Layout.ShortSize (L : Layout) (m : World) (z b r i a : m.D) : Prop :=
  ∃ u, m.O.le u (m.O.len z) ∧ Tally m.O false z b r i (m.O.len i) u ∧
    ∃ v, m.O.le v (m.O.len z) ∧ Tally m.O true z b r i (m.O.len i) v ∧
      m.R.addFn (L.span m u v) (m.R.emb L.tail.length)=a

theorem Layout.ShortSize.defn (L : Layout) (m : World) : Def5 m.O (L.ShortSize m) := by
  intro Γ z b r i a hz hb hr hi ha
  unfold ShortSize
  apply hz.sharpEx
  intro Δ s e u hu
  apply (Tally.defn false (hz.lift e) (hb.lift e) (hr.lift e)
    (hi.lift e) (hi.len.lift e) hu).and
  apply (hz.lift e).sharpEx
  intro Θ t f v hv
  have g := e.comp f
  exact (Tally.defn true (hz.lift g) (hb.lift g) (hr.lift g)
    (hi.lift g) (hi.len.lift g) hv).and
    ((Num.radd m.h (span.num (m:=m) L (hu.lift f) hv) (Num.emb m.h Θ _)).eqS (ha.lift g))

def Layout.Check (L : Layout) (m : World) (z b r i : m.D) (w : m.R.Word) : Prop :=
  L.ShortSize m z b r i (m.h.size w) ∧
    ∀ t, m.O.le t (m.O.len w.code) → m.R.LT t (offset m (m.h.size w)) →
      (Bit m.O w.raw t ↔ L.Read m z b r i t)

theorem Layout.Check.defn (L : Layout) (hz : Num m.O Γ Z) (hb : Num m.O Γ B)
    (hr : Num m.O Γ P) (hi : Num m.O Γ I) (hv : WNum m.h Γ V) :
    Pred m.O Γ (fun x => L.Check m (Z x) (B x) (P x) (I x) (V x)) := by
  unfold Check
  apply (ShortSize.defn L m hz hb hr hi hv.code.len.half.half).and
  apply hv.code.sharpAll
  intro Δ s e t ht
  have hoff := Num.rmul m.h hv.code.len.half.half (Num.emb m.h Γ 4)
  exact (((hoff.lift e).leS ht).neg).imp ((Bit.definable (hv.raw.lift e) ht).iff
    (Read.defn L m (hz.lift e) (hb.lift e) (hr.lift e) (hi.lift e) ht))

variable (g : Budget.Block m.h (m.O.len z) b r)
include g

theorem Layout.Check.iff {L : Layout} (le : m.O.le (m.O.len i) b) :
    L.Check m z b r i w ↔ L.Prints m z b r i w := by
  constructor
  · rintro ⟨⟨u,_,hu,v,_,hv,e⟩,t⟩
    refine ⟨⟨_,⟨u,hu,v,hv,rfl⟩,e⟩,fun j hj => t j ?_ hj⟩
    change m.O.le _ (m.h.lenOps.len w.code)
    rw [(size_jump w).code_len w]
    exact m.R.trans (m.R.le_of_lt hj) (m.R.le_add_right ..)
  · rintro ⟨⟨_,⟨u,hu,v,hv,rfl⟩,e⟩,t⟩
    have bd (d) {s} (h : Tally m.O d z b r i (m.O.len i) s) :=
      m.h.discrete.trans ((tally_law m.h g d i).bound le h) (m.h.discrete.trans le g.fits)
    exact ⟨⟨u,bd false hu,hu,v,bd true hv,hv,e⟩,fun j _ => t j⟩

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
    exact advance g le (Index.standard m _) (Index.standard m _) d pos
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

omit g in
theorem all_names (m : World) (p : m.D) (W : List Nat) :
    ∃ z b r, Budget.Block m.h (m.O.len z) b r ∧
      ∀ u : m.R.Word, u.isName → m.O.le (m.h.size u) (m.O.len p) →
        ∃ i, Index m u i ∧ m.O.le (m.O.len i) b ∧
          ∃ w, (layout W).Check m z b r i w ∧
            m.O.le (m.h.size w) (m.R.mulFn (m.R.emb (layout W).rate) (m.h.size u)) ∧
            ∀ w', (layout W).Check m z b r i w' → w'=w := by
  obtain ⟨z,b,r,g,_,hi⟩ := reserve m.h p 0
  refine ⟨z,b,r,g,?_⟩
  intro u hu hp
  obtain ⟨i,idx⟩ := Index.exists_index (m:=m) hu
  rw [idx.size] at hp
  have le := m.h.discrete.trans (m.h.len_mono (m.h.discrete.trans
    (le_add m.h i m.O.one) hp)) hi
  obtain ⟨w,h⟩ := Layout.Prints.total g (layout W) le
  exact ⟨i,idx,le,w,(Layout.Check.iff g le).mpr h,bound g le idx h,
    fun _ f => ((Layout.Check.iff g le).mp f).unique g le h⟩

end
end SIT.Sharp.Names

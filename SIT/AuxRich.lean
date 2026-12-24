import SIT.AuxAccess
import SIT.AuxWorld

/-!
# Fresh names in canonical worlds

An existential in a rich world has a witness equal to a variable outside
any prescribed finite list. Copying the value of another variable keeps
this property. We first give the copied value a fresh name so that the
equality axiom applies after commuting the quantifiers.
-/

namespace SIT.Aux
variable {P : Type}
open Form

variable {b : List Fm} {w u : World P b} {x y z : Nat}

private theorem keep_eq (r : Rel x w u) (hy : x ≠ y) (hz : x ≠ z) :
    w.holds (Form.eq y z) ↔ u.holds (Form.eq y z) :=
  r.preserve (a := Form.eq y z) True.intro (by simp [Form.eq, Fresh, Atom.vars, hy, hz])

/-- Two x-alternatives assigning x the value of y agree on formulas
where y has no free occurrence. -/
theorem Rel.copy_preserve (r : Rel x w u)
    (hw : w.holds (Form.eq x y)) (hu : u.holds (Form.eq x y))
    {a : Form P} (ha : a.WF) (hf : a.Fresh y) (h : w.holds a) : u.holds a := by
  have hv := w.mp (w.thm (Provable.vac_of_fresh ha hf)) h
  have hstep := w.mp (w.mp (w.ax (.ax12 x y a)) hw) hv
  exact u.mp (r _ hstep) hu

theorem Rich.aliases [Index P] (h : Rich w) (x : Nat) (l : List Nat) :
    ∃ y, y ∉ l ∧ w.holds (Form.eq x y) := by
  have he := w.ax (.den (x + 1) x (by omega))
  obtain ⟨y, hy, hex⟩ := h (x + 1) (Form.eq (x + 1) x) True.intro he ((x + 1) :: l)
  simp only [List.mem_cons, not_or] at hy
  obtain ⟨v, r, hv⟩ := (w.ex_iff _ _).mp hex
  obtain ⟨hzy, hzx⟩ := (v.conj_iff _ _).mp hv
  have hxz := v.mp (v.ax (.eqSymm _ _)) hzx
  have hxy := v.mp (v.mp (v.ax (.eqTrans _ _ _)) hxz) hzy
  exact ⟨y, hy.2, (keep_eq r (by omega : x + 1 ≠ x) (Ne.symm hy.1)).mpr hxy⟩

private theorem move_in [Index P] (r : Rel x w u) (hzx : z ≠ x) (hzy : z ≠ y)
    (hxy : u.holds (Form.eq x y)) {a : Form P} (he : u.holds (ex z a)) :
    w.holds (ex z (ex x (conj (Form.eq x y) a))) := by
  obtain ⟨v, s, hv⟩ := (u.ex_iff _ _).mp he
  have hvxy := (keep_eq s hzx hzy).mp hxy
  apply w.ex_comm x z
  exact (w.ex_iff _ _).mpr ⟨u, r, (u.ex_iff _ _).mpr
    ⟨v, s, (v.conj_iff _ _).mpr ⟨hvxy, hv⟩⟩⟩

private theorem move_out [Index P] {k : Nat} (hzx : z ≠ x) (hzy : z ≠ y) (hkx : k ≠ x)
    {a : Form P} (he : w.holds (ex z (conj (Form.eq z k) (ex x (conj (Form.eq x y) a))))) :
    ∃ v, Rel x w v ∧ v.holds (Form.eq x y) ∧ v.holds (ex z (conj (Form.eq z k) a)) := by
  obtain ⟨s, rs, hs⟩ := (w.ex_iff _ _).mp he
  obtain ⟨hszk, hse⟩ := (s.conj_iff _ _).mp hs
  obtain ⟨t, rt, ht⟩ := (s.ex_iff _ _).mp hse
  obtain ⟨htxy, hta⟩ := (t.conj_iff _ _).mp ht
  have htzk := (keep_eq rt hzx.symm hkx.symm).mp hszk
  let matrix : Form P := conj (Form.eq x y) (conj (Form.eq z k) a)
  have hmat : t.holds matrix := (t.conj_iff _ _).mpr
    ⟨htxy, (t.conj_iff _ _).mpr ⟨htzk, hta⟩⟩
  have swapped := w.ex_comm z x matrix ((w.ex_iff _ _).mpr
    ⟨s, rs, (s.ex_iff _ _).mpr ⟨t, rt, hmat⟩⟩)
  obtain ⟨v, rv, hv⟩ := (w.ex_iff _ _).mp swapped
  obtain ⟨d, rd, hd⟩ := (v.ex_iff _ _).mp hv
  obtain ⟨hdxy, hda⟩ := (d.conj_iff _ _).mp hd
  exact ⟨v, rv, (keep_eq rd hzx hzy).mpr hdxy, (v.ex_iff _ _).mpr ⟨d, rd, hda⟩⟩

theorem Rich.update [Index P] (h : Rich w) (r : Rel x w u) (hne : x ≠ y)
    (hu : u.holds (Form.eq x y)) : Rich u := by
  intro z a ha he l
  by_cases hzx : z = x
  · subst z
    have hwe := (r.preserve (a := ex x a) ha (Or.inl rfl)).mpr he
    obtain ⟨k, hk, hwk⟩ := h x a ha hwe l
    exact ⟨k, hk, (r.preserve (a := ex x (conj (Form.eq x k) a))
      ⟨True.intro, ha⟩ (Or.inl rfl)).mp hwk⟩
  obtain ⟨d, hd, hyd⟩ := h.aliases y (x :: z :: a.vars)
  simp only [List.mem_cons, not_or] at hd
  have hud := (keep_eq r hne (Ne.symm hd.1)).mp hyd
  have hxd := u.mp (u.mp (u.ax (.eqTrans _ _ _)) hu) hud
  have hin := move_in r hzx (Ne.symm hd.2.1) hxd he
  obtain ⟨k, hk, hwk⟩ := h z (ex x (conj (Form.eq x d) a))
    ⟨True.intro, ha⟩ hin (x :: d :: l)
  simp only [List.mem_cons, not_or] at hk
  obtain ⟨v, rv, hvd, hve⟩ := move_out hzx (Ne.symm hd.2.1) hk.1 hwk
  have hf : (ex z (conj (Form.eq z k) a)).Fresh d :=
    Or.inr ⟨by simp [Form.eq, Fresh, Atom.vars, hd.2.1, Ne.symm hk.2.1],
      fresh_of_not_mem_vars hd.2.2⟩
  exact ⟨k, hk.2.2, (rv.symm.trans r).copy_preserve hvd hxd
    ⟨True.intro, ha⟩ hf hve⟩

end SIT.Aux

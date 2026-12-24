import SIT.WordModel

/-!
An isolated test of the induction needed for the original numerical coding.
No theorem here takes a Param.Model or assumes Str.Induction. The only
induction hypothesis needed for divisibility is validity of one explicit
induction axiom, with bounded existential quantifiers and an open matrix.
-/

namespace SIT.FragScale
open Semantics Form
variable {D : Type} {M : Str D} (R : RingOps M)

def openMatrix : Fm → Bool
  | .atom _ => true
  | .neg a => openMatrix a
  | .imp a b | .iff a b => openMatrix a && openMatrix b
  | _ => false

/-- Syntactic fragment consisting of a bounded existential prefix
    followed by a quantifier-free matrix in the original graph language. -/
def existentialPrefix : Fm → Bool
  | .neg (.bd i b (.neg a)) => (i != b) && existentialPrefix a
  | a => openMatrix a

private def exLe (i b : Nat) (a : Fm) : Fm := neg (bd i b (neg a))

/-- 0 = stage, 2 = s, 3 = t, 4 = common factor, 5,6 = residual factors,
    7 = sum witness, 8 = one. Once the first residual is one we may stop. -/
def matrix : Fm :=
  exLe 4 2 (exLe 5 2 (exLe 6 3 (exLe 7 2
    (conj (atom (.mul 4 5 2)) (conj (atom (.mul 4 6 3))
       (imp (neg (Form.eq 5 8)) (atom (.add 0 5 7))))))))

theorem shape : existentialPrefix matrix = true := by decide
theorem bounded : matrix.bounded = true := by decide
theorem fresh : 1 ∉ matrix.vars := by decide

def Stage (s t h : D) : Prop :=
  ∃ d, M.le d s ∧ ∃ u, M.le u s ∧ ∃ v, M.le v t ∧
    R.mulFn d u = s ∧ R.mulFn d v = t ∧
    (u ≠ R.emb 1 → M.le (R.addFn h u) s)

theorem sat_matrix (σ : Val D) (one : σ 8 = R.emb 1) :
    M.sat σ matrix ↔ Stage R (σ 2) (σ 3) (σ 0) := by
  classical
  simp only [matrix, exLe, Str.sat_conj, Str.sat, Str.atomic, Form.eq,
    Semantics.set, R.mul_iff, R.add_iff]
  simp [one, Stage]
  constructor
  · rintro ⟨d,hd,u,hu,v,hv,e,he,hs,ht,h⟩
    exact ⟨d,hd,u,hu,v,hv,hs,ht,fun ne => (h ne).symm ▸ he⟩
  · rintro ⟨d,hd,u,hu,v,hv,hs,ht,h⟩
    by_cases e : u = R.emb 1
    · exact ⟨d,hd,u,hu,v,hv,σ 2,R.refl _,hs,ht,fun ne => (ne e).elim⟩
    · exact ⟨d,hd,u,hu,v,hv,_,h e,hs,ht,fun _ => rfl⟩

/-- Specialize the reasoning in Str.induct to the single axiom we need. -/
private theorem single (ax : M.Valid matrix.inductionAx) (σ : Val D)
    (start : ∀ i, M.zero i → M.sat (set σ 0 i) matrix)
    (step : ∀ i j, M.succ i j → M.sat (set σ 0 i) matrix → M.sat (set σ 0 j) matrix)
    (d : D) : M.sat (set σ 0 d) matrix := by
  have erase (i j : D) :
      M.sat (set (set σ 1 i) 0 j) matrix ↔ M.sat (set σ 0 j) matrix := by
    apply M.sat_free
    intro k hk
    have h : k ≠ 1 := by
      rintro rfl
      exact hk (Form.fresh_of_not_mem_vars fresh)
    simp [Semantics.set,h]
  have inst := ax σ
  simp only [Form.inductionAx, Form.eq, Str.sat, Str.sat_conj, Str.atomic,
    set_self, set_other (by decide : 1 ≠ 0), erase] at inst
  exact inst ⟨start, fun i hi j hij => step i j hij (hi i rfl)⟩ d

variable {s t : D}

theorem advance (hs : R.Pow s) (ht : R.Pow t) (ord : M.le s t)
    (h : D) (old : Stage R s t h) : Stage R s t (R.addFn h (R.emb 1)) := by
  obtain ⟨d,hd,u,hu,v,hv,eu,ev,w⟩ := old
  by_cases stop : u = R.emb 1
  · exact ⟨d,hd,u,hu,v,hv,eu,ev, fun hn => (hn stop).elim⟩
  have pu := R.pow_factor hs (b := u) ⟨d, (R.mul_comm u d).trans eu⟩
  have pv := R.pow_factor ht (b := v) ⟨d, (R.mul_comm v d).trans ev⟩
  have nz := R.dvd_ne_zero (a := d) ⟨u,eu⟩ hs.1
  have uv : M.le u v := (R.mul_le_left _ _ d nz).mp (by rwa [eu,ev])
  have nv : v ≠ R.emb 1 := by
    intro e
    exact stop (R.antisymm (e ▸ uv) ((R.one_le_iff _).mpr pu.1))
  obtain ⟨a,ea,pa⟩ := R.pow_decomp pu stop
  obtain ⟨b,eb,_⟩ := R.pow_decomp pv nv
  have sa : R.mulFn (R.mulFn d (R.emb 2)) a = s := by rw [R.mul_assoc, ← ea, eu]
  have tb : R.mulFn (R.mulFn d (R.emb 2)) b = t := by rw [R.mul_assoc, ← eb, ev]
  refine ⟨_, R.dvd_le ⟨a,sa⟩ hs.1, a,
    R.dvd_le ⟨_,(R.mul_comm _ _).trans sa⟩ hs.1, b,
    R.dvd_le ⟨_,(R.mul_comm _ _).trans tb⟩ ht.1, sa,tb,?_⟩
  intro _
  rw [R.add_assoc]
  apply R.trans _ (w stop)
  apply (R.add_le_left _ _ _).mpr
  rw [ea, R.two_mul]
  exact (R.add_le _ _ _).mpr ((R.one_le_iff _).mpr pa.1)

theorem pow_dvd (ax : M.Valid matrix.inductionAx) (hs : R.Pow s)
    (ht : R.Pow t) (ord : M.le s t) : R.Dvd s t := by
  let σ : Val D := fun i => if i = 2 then s else if i = 3 then t else R.emb 1
  have iff_at (h : D) : M.sat (set σ 0 h) matrix ↔ Stage R s t h :=
    sat_matrix R (set σ 0 h) rfl
  have run : Stage R s t s := by
    apply (iff_at s).mp
    refine single ax σ ?_ ?_ _
    · intro i hi
      apply (iff_at i).mpr
      rw [(R.zero _).mp hi]
      exact ⟨_,(R.one_le_iff _).mpr hs.1,s,R.refl _,t,R.refl _,R.one_mul _,R.one_mul _,
        fun _ => by rw [R.zero_add]; exact R.refl _⟩
    · intro i j step ih
      apply (iff_at j).mpr
      rw [← (R.succ_iff _ _).mp step]
      exact advance R hs ht ord i ((iff_at i).mp ih)
  obtain ⟨d,_,u,_,v,_,eu,ev,w⟩ := run
  have pu := R.pow_factor hs (b := u) ⟨d, (R.mul_comm u d).trans eu⟩
  have done : u = R.emb 1 := by
    apply Classical.byContradiction
    intro ne
    exact R.lt_add_of_pos_right s ((R.pos_iff _).mpr pu.1) (w ne)
  rw [done, R.mul_one] at eu
  exact ⟨v,eu ▸ ev⟩

/-- This is the conclusion of RingOps.radix_split. The arithmetic of the
    residue follows Radix.lean, with only the divisibility step changed. -/
theorem radix_split (ax : M.Valid matrix.inductionAx) (hs : R.Radix s)
    (ht : R.Radix t) (ord : M.le s t) :
    ∃ q, R.Radix q ∧ R.mulFn s q = t := by
  obtain ⟨q,eq⟩ := pow_dvd R ax hs.1 ht.1 ord
  have hq := R.pow_factor ht.1 (b := q) ⟨s, (R.mul_comm q s).trans eq⟩
  refine ⟨q,⟨hq,?_⟩,eq⟩
  obtain ⟨u,hu⟩ := hs.2
  obtain ⟨v,hv⟩ := ht.2
  rw [hu, R.add_mul, R.one_mul, R.mul_assoc, hv] at eq
  have nz : R.emb 15 ≠ R.emb 0 := fun e => absurd (R.inj e) (by decide)
  have hle : M.le (R.mulFn u q) v := by
    apply (R.mul_le _ _ _ nz).mp
    rw [R.mul_comm _ (R.emb 15), R.mul_comm v (R.emb 15)]
    apply (R.add_le_left _ _ (R.emb 1)).mp
    rw [← eq]
    exact (R.add_le _ _ _).mpr ((R.one_le_iff q).mpr hq.1)
  obtain ⟨w,hw⟩ := (R.le_iff _ _).mp hle
  refine ⟨w,R.add_cancel (z := R.mulFn (R.emb 15) (R.mulFn u q)) ?_⟩
  rw [eq,R.add_assoc,← R.mul_add,R.add_comm w,hw]

/-- The precise scale separation needed for sentinel coding. -/
def Gap : Prop := ∀ s t, R.Radix s → R.Radix t → R.LT s t → M.le (R.addFn s s) t

theorem gap_of_single (ax : M.Valid matrix.inductionAx) : Gap R := by
  intro s t hs ht lt
  obtain ⟨q,eq⟩ := pow_dvd R ax hs.1 ht.1 (R.le_of_lt lt)
  have h : R.LT (R.emb 1) q := (R.mul_lt_left _ _ s hs.1.1).mp (by rwa [R.mul_one,eq])
  have le := R.mul_le_mul_left s ((R.lt_iff _ _).mp h)
  rwa [R.mul_add, R.mul_one, eq] at le

theorem code_injective_iff :
    (∀ a b : R.Word, a.code = b.code → a = b) ↔ Gap R := by
  constructor
  · intro inj s t hs ht lt
    apply Classical.byContradiction
    intro bad
    obtain ⟨r,eq⟩ := (R.le_iff _ _).mp (R.le_of_lt lt)
    have small : R.LT r s := (R.add_lt_left _ _ s).mp (by rw [eq]; exact bad)
    let a : R.Word := ⟨s,r,hs,small⟩
    let b : R.Word := ⟨t,R.emb 0,ht,(R.pos_iff _).mpr ht.1.1⟩
    have same : a.code = b.code := (R.add_comm r s).trans (eq.trans (R.zero_add t).symm)
    exact R.ne_of_lt lt (congrArg RingOps.Word.scale (inj a b same))
  · intro gap a b same
    have mono (x y : R.Word) (lt : R.LT x.scale y.scale) : R.LT x.code y.code :=
      R.lt_of_lt_of_le x.code_lt_twice (R.trans (gap _ _ x.radix y.radix lt) y.scale_le_code)
    have eq : a.scale = b.scale := R.antisymm
      (R.le_of_not_lt fun h => R.ne_of_lt (mono b a h) same.symm)
      (R.le_of_not_lt fun h => R.ne_of_lt (mono a b h) same)
    unfold RingOps.Word.code at same
    rw [eq] at same
    exact RingOps.Word.ext eq (R.add_cancel same)

theorem code_injective (ax : M.Valid matrix.inductionAx) :
    ∀ a b : R.Word, a.code = b.code → a = b :=
  (code_injective_iff R).mpr (gap_of_single R ax)

/-- An interface for theories admitting induction on this syntactic subclass. -/
theorem code_injective_of_prefix
    (ind : ∀ f : Fm, existentialPrefix f = true → 1 ∉ f.vars → M.Valid f.inductionAx) :
    ∀ a b : R.Word, a.code = b.code → a = b :=
  code_injective R (ind matrix shape fresh)

end SIT.FragScale

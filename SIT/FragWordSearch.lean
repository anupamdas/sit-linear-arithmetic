import SIT.FragWord

/-!
# Greatest witnesses and internal radix positions

Maximise a predicate P bounded by b via induction on h in
`∃ q ≥ h, P q`. To invoke this lemma one must exhibit a bounded
existential formula defining that assertion at each h. Inside an actual
word of scale x, testing a smaller radix q requires only a divisor
witness and its residue, all bounded by x.
-/

namespace SIT.FragWord
open Semantics Form
variable {D : Type} {M : Str D} (R : RingOps M)

include R in
theorem greatest (ind : Weak M) {P : D → Prop} (b : D)
    (σ : Val D) (a : Fm) (ha : FragScale.existentialPrefix a = true) (hf : 1 ∉ a.vars)
    (defP : ∀ h, M.sat (set σ 0 h) a ↔ ∃ q, M.le h q ∧ P q)
    (ex : ∃ q, P q) (bounded : ∀ q, P q → M.le q b) :
    ∃ q, P q ∧ ∀ r, P r → M.le r q := by
  apply Classical.byContradiction
  intro none
  have start : ∀ d, M.zero d → ∃ q, M.le d q ∧ P q := by
    intro d hz
    rw [(R.zero _).mp hz]
    obtain ⟨q,hq⟩ := ex
    exact ⟨q,R.least _,hq⟩
  have step : ∀ i j, M.succ i j → (∃ q, M.le i q ∧ P q) → ∃ q, M.le j q ∧ P q := by
    rintro i j he ⟨q,hq,pq⟩
    rw [← (R.succ_iff _ _).mp he]
    by_cases existsAbove : ∃ r, R.LT q r ∧ P r
    · obtain ⟨r,hr,pr⟩ := existsAbove
      exact ⟨r,R.discrete (R.lt_of_le_of_lt hq hr),pr⟩
    exact (none ⟨q,pq,fun r pr => R.le_of_not_lt (fun t => existsAbove ⟨r,t,pr⟩)⟩).elim
  obtain ⟨q,hq,pq⟩ := induct_iff ind σ a ha hf defP start step (R.addFn b (R.emb 1))
  exact R.lt_succ b (R.trans hq (bounded _ pq))

/-- A prefix with all its witnesses below the given scale. -/
def exs (cap : Nat) : List Nat → Fm → Fm
  | [], a => a
  | i :: is, a => neg (bd i cap (neg (exs cap is a)))

/-- The arithmetic test for q being a radix at most the ambient scale x. -/
def RadixAt (x q : D) :=
  M.le q x ∧ ∃ k, M.le k x ∧ ∃ u, M.le u x ∧ ∃ v, M.le v x ∧
    R.mulFn q k = x ∧ R.mulFn (R.emb 15) u = v ∧ R.addFn (R.emb 1) v = q

theorem radix_at (ind : Weak M) {x : D} (hx : R.Radix x) (q : D) :
    RadixAt R x q ↔ R.Radix q ∧ M.le q x := by
  constructor
  · rintro ⟨hq,k,_,u,_,v,_,eq,eu,ev⟩
    exact ⟨⟨R.pow_factor hx.1 ⟨k,eq⟩,u,by rw [eu,ev]⟩,hq⟩
  · rintro ⟨hq,h⟩
    obtain ⟨k,_,eq⟩ := radix_split R ind hq hx h
    obtain ⟨u,hu⟩ := hq.2
    have hk : M.le k x := R.dvd_le ⟨q,(R.mul_comm _ _).trans eq⟩ hx.1.1
    have hv : M.le (R.mulFn (R.emb 15) u) x :=
      R.trans (R.le_add_left _ (R.emb 1)) (hu ▸ h : M.le (R.addFn (R.emb 1) (R.mulFn (R.emb 15) u)) x)
    have ub := R.trans (R.le_mul_of_pos_left u ((R.lt_emb 0 15).mpr (by decide))) hv
    exact ⟨h,k,hk,u,ub,_,hv,eq,rfl,hu.symm⟩

/-- 0 counts stages, 2 is the input radix, 3 and 4 represent 1 and 15.
    Position 5 is the trial root; 6–8 certify radix and 9 is its square. -/
def squareMatrix : Fm :=
  exs 2 [5,6,7,8,9]
    (conj (atom (.le 0 5)) (conj (atom (.mul 5 6 2))
      (conj (atom (.mul 4 7 8)) (conj (atom (.add 3 8 5)) (atom (.mul 5 5 9))))))

theorem square_shape : FragScale.existentialPrefix squareMatrix = true := by decide
theorem square_fresh : 1 ∉ squareMatrix.vars := by decide

theorem square_sat (ind : Weak M) (σ : Val D) (hx : R.Radix (σ 2))
    (one : σ 3 = R.emb 1) (fifteen : σ 4 = R.emb 15) :
    M.sat σ squareMatrix ↔ ∃ q, M.le (σ 0) q ∧ R.Radix q ∧ M.le (R.mulFn q q) (σ 2) := by
  classical
  simp only [squareMatrix, exs, Str.sat_conj, Str.sat, Str.atomic, Semantics.set,
    R.mul_iff, R.add_iff]
  simp [one,fifteen]
  constructor
  · rintro ⟨q,hq,k,hk,u,hu,v,hv,t,ht,le,e,eu,ev,eq⟩
    have h := (radix_at R ind hx q).mp ⟨hq,k,hk,u,hu,v,hv,e,eu,ev⟩
    exact ⟨q,le,h.1,eq.symm ▸ ht⟩
  · rintro ⟨q,le,hq,ht⟩
    have h := R.trans (R.le_mul_of_pos_right q ((R.pos_iff _).mpr hq.1.1)) ht
    obtain ⟨h',k,hk,u,hu,v,hv,e,eu,ev⟩ := (radix_at R ind hx q).mpr ⟨hq,h⟩
    exact ⟨q,h',k,hk,u,hu,v,hv,_,ht,le,e,eu,ev,rfl⟩

theorem maximal_root (ind : Weak M) {x : D} (hx : R.Radix x) :
    ∃ q, (R.Radix q ∧ M.le (R.mulFn q q) x) ∧
      ∀ r, R.Radix r ∧ M.le (R.mulFn r r) x → M.le r q := by
  let σ : Val D
    | 2 => x
    | 3 => R.emb 1
    | _ => R.emb 15
  apply greatest R ind x σ squareMatrix square_shape square_fresh
  · intro h
    exact square_sat R ind (set σ 0 h) hx rfl rfl
  · exact ⟨R.emb 1,R.radix_one,by rw [R.one_mul]; exact (R.one_le_iff _).mpr hx.1.1⟩
  · rintro q ⟨hq,ht⟩
    exact R.trans (R.le_mul_of_pos_right q ((R.pos_iff _).mpr hq.1.1)) ht

end SIT.FragWord

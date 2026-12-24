import Rank.Allowed
import Rank.Printed

/-!
# The gap theorem for the actual bit changes of the submodel

Every scale window contains a relatively wide closed interval, avoiding
all transitions. The model here is the very same subtype used in the
proof of the printed axioms, including the witnesses for lengthF.
-/

namespace Rank
open Finset SIT SIT.FragBuss SIT.Sharp
variable {K D : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  {A : Binary K} {G : Grid A} {B C H x y : K} {p : K → Prop} {R : Ops D}

namespace Window

variable {W : Window G H} {d : ℕ} {v : ℕ → K}

theorem Describes.near (h : W.Describes B d v x) (e : B ≤ C) (s : Finset (ℕ → K))
    (hv : v ∈ s) (l : 0 ≤ x) (u : x ≤ H) :
    W.S.Near A.dyadic C H (range d) s id x := by
  obtain ⟨w,a,z,f,b,t,hx⟩ := h
  obtain ⟨r,g,hb,hr,hg,hz,c,ha⟩ := b.inc e
  refine ⟨l,u,v,hv,w,r,g,z,?_,hb,hr,hg,hz,c,t,?_⟩
  · intro i hi
    obtain ⟨m,n,q⟩ := f i hi
    exact ⟨m,n,q.trans e⟩
  · rw [ha] at hx
    exact hx

theorem Classified.gaps (h : W.Classified p) :
    Gaps H (fun x => 0 ≤ x ∧ x ≤ H ∧ p x) := by
  obtain ⟨d,m,h⟩ := h
  obtain ⟨B,b,hd⟩ := W.budget m d
  obtain ⟨s,t⟩ := h B b
  let C := ((m+1:ℕ):K)*B
  have lB := zero_le_one.trans b.l
  have eq : C = (m:K)*B + B := by unfold C; rw [Nat.cast_succ,add_mul,one_mul]
  have n := mul_nonneg (Nat.cast_nonneg m) lB
  have l : 1 ≤ C := by linarith [b.l]
  have hd' : (2*C)^(2^(range d).card) < W.S.Q := by
    rwa [card_range,show 2*C = 2*((m+1:ℕ):K)*B by unfold C; ring]
  have f : 2*H*W.S.Q ≤ C*W.S.b := W.separation.trans
    (le_mul_of_one_le_left W.S.bp.le l)
  apply (W.S.local_gaps A.dyadic W.hp (range d) s id l hd' f).mono
  rintro x ⟨xl,xu,hx⟩
  obtain ⟨v,hv,e⟩ := t x (Or.inl hx)
  exact e.near (by linarith) s hv xl xu

variable (W)

include W in
theorem interval (h : G.Allowed p) (a : K) :
    ∃ u v, a ≤ u ∧ v ≤ a+H ∧ Wide H u v ∧ ∀ x, u ≤ x → x ≤ v → ¬p x := by
  have f := (W.allowed (h.translate (-a))).gaps
  obtain ⟨u,v,lu,lv,w,e⟩ := f 0 H ⟨1,by simp⟩
  refine ⟨a+u,a+v,by linarith,by linarith,?_,?_⟩
  · simpa only [Wide,add_sub_add_left_eq_sub] using w
  intro x l r g
  exact e (x-a) (by linarith) (by linarith)
    ⟨by linarith,by linarith,by rwa [sub_neg_eq_add,sub_add_cancel]⟩

end Window

namespace Face
variable (V : Face A R) (G : Grid A) (W : Window G H)

def flip (x i : D) := ¬ (Bit R x i ↔ Bit R x (R.succ i))

theorem act {x i : D} (h : flip (R := R) x i) : A.active (V.val x) (V.val i) := by
  refine ⟨V.int _,V.nn _,.inr (A.changed (V.int i) ?_)⟩
  rw [flip,V.read_bit,V.read_bit,V.succ] at h
  exact h

include W in
theorem missing (z : (V.domain G).El) (a : K) :
    ∃ u v, a ≤ u ∧ v ≤ a+H ∧ Wide H u v ∧
      ∀ i, u ≤ V.val i → V.val i ≤ v → ¬flip (R := R) z.val i := by
  have h : V.present G z.val := z.property
  obtain ⟨u,v,lu,rv,w,g⟩ := W.interval h.2 a
  exact ⟨u,v,lu,rv,w,fun i e f b => g _ e f (V.act b)⟩

end Face
end Rank

import SIT.ScanPairs

/-!
# Arity balances on arbitrary words of an arithmetic model

The two counters are represented by radix places. Their ratio need
never exist as a number in the model. A forest of k trees reaches
a deficit of k at its end and at no earlier position. Only k, the
number of children in a fixed grammar rule, is a standard natural.
-/

namespace SIT.Scan
open Semantics.RingOps
open Param (Model)

structure Weight (m : Model) where
  pos : m.R.Word → m.D
  neg : m.R.Word → m.D
  pos_radix : ∀ {x}, (m.R.stream m.ind).clean x → m.R.Radix (pos x)
  neg_radix : ∀ {x}, (m.R.stream m.ind).clean x → m.R.Radix (neg x)
  pos_empty : pos (m.R.stream m.ind).empty = m.R.emb 1
  neg_empty : neg (m.R.stream m.ind).empty = m.R.emb 1
  pos_cat : ∀ {x y}, (m.R.stream m.ind).clean x → (m.R.stream m.ind).clean y →
    pos (x ⋄ y) = m.R.mulFn (pos x) (pos y)
  neg_cat : ∀ {x y}, (m.R.stream m.ind).clean x → (m.R.stream m.ind).clean y →
    neg (x ⋄ y) = m.R.mulFn (neg x) (neg y)

namespace Weight
variable {m : Model} {W : Weight m} {x y p q r a b : m.R.Word} {k n : Nat}
local notation "S" => (m.R.stream m.ind)

structure Forest (W : Weight m) (x : m.R.Word) (k : Nat) : Prop where
  clean : (S).clean x
  sum : W.neg x = m.R.mulFn (W.pos x) (m.R.emb (16^k))
  before : ∀ p, Pref p x → p ≠ x → m.R.LT (W.neg p) (m.R.mulFn (W.pos p) (m.R.emb (16^k)))

abbrev Tree (W : Weight m) (x : m.R.Word) := W.Forest x 1

structure Arity (W : Weight m) (r : m.R.Word) (k : Nat) : Prop where
  one : One r
  clean : (S).clean r
  score : m.R.mulFn (W.neg r) (m.R.emb (16^k)) = m.R.mulFn (W.pos r) (m.R.emb 16)

theorem clean_parts (h : (S).clean (x ⋄ y)) : (S).clean x ∧ (S).clean y := by
  constructor
  · rintro ⟨u,v,rfl⟩
    exact h ⟨_,_,assoc ..⟩
  · rintro ⟨u,v,rfl⟩
    exact h ⟨x ⋄ u,v,by simp only [join,(S).assoc]⟩

theorem clean_pref (h : (S).clean x) (g : Pref p x) : (S).clean p := by
  obtain ⟨_,rfl⟩ := g
  exact (clean_parts h).1

theorem pref_empty (x : m.R.Word) : Pref (S).empty x := ⟨x,(leftId _).symm⟩

theorem pref_join (h : Pref p (x ⋄ y)) (ne : p ≠ x ⋄ y) :
    (Pref p x ∧ p ≠ x) ∨ ∃ u, p = x ⋄ u ∧ Pref u y ∧ u ≠ y := by
  by_cases he : p = x
  · subst p
    exact .inr ⟨_,(rightId x).symm,pref_empty _,fun e => ne (by rw [← e,rightId])⟩
  obtain ⟨v,hv⟩ := h
  rcases (S).compare hv with ⟨u,hu,hy⟩|⟨u,hu,_⟩
  · exact .inr ⟨u,hu,⟨v,hy⟩,fun e => ne (by rw [hu,e])⟩
  · exact .inl ⟨⟨u,hu⟩,he⟩

theorem pref_one (hr : One r) (h : Pref p r) (ne : p ≠ r) : p = (S).empty := by
  apply (Word.eq_empty _).mpr
  apply Classical.byContradiction
  intro e
  exact ne (h.eq (m.R.antisymm h.le (by
    rw [show r.scale = _ from hr]
    exact m.R.radix_least p.radix e)))

theorem forest_empty (W : Weight m) : W.Forest (S).empty 0 := by
  refine ⟨(S).clean_empty,?_,?_⟩
  · rw [W.pos_empty,W.neg_empty,m.R.one_mul]
  · rintro p ⟨u,h⟩ ne
    exact (ne ((S).unit h.symm).1).elim

theorem Forest.zero (h : W.Forest x 0) : x = (S).empty := by
  apply Classical.byContradiction
  intro ne
  have ht := h.before _ (pref_empty x) (Ne.symm ne)
  rw [W.pos_empty,W.neg_empty,m.R.one_mul] at ht
  exact ht (m.R.refl _)

theorem Forest.unique (hx : W.Forest x k) (hy : W.Forest y k)
    (h : Pref x y) : x = y := by
  apply Classical.byContradiction
  intro ne
  have lt := hy.before _ h ne
  rw [hx.sum] at lt
  exact lt (m.R.refl _)

theorem Forest.prefix (hx : W.Forest x k) (hy : W.Forest y k)
    (e : x ⋄ a = y ⋄ b) : x = y ∧ a = b := by
  have h : x = y := by
    rcases (S).compare e with ⟨u,hu,_⟩|⟨u,hu,_⟩
    · exact hx.unique hy ⟨u,hu⟩
    · exact (hy.unique hx ⟨u,hu⟩).symm
  exact ⟨h,(S).leftCancel (h ▸ e)⟩

theorem radix_gap {u v : m.D} (hu : m.R.Radix u) (hv : m.R.Radix v) (h : m.R.LT u v) :
    m.M.le (m.R.mulFn u (m.R.emb 16)) v := by
  obtain ⟨q,hq,he⟩ := m.R.radix_split m.ind hu hv (m.R.le_of_lt h)
  have hq1 : q ≠ m.R.emb 1 := by
    intro h1
    rw [h1,m.R.mul_one] at he
    exact m.R.ne_of_lt h he
  rw [← he]
  exact m.R.mul_le_mul_left _ (m.R.radix_least hq hq1)

theorem Tree.before_le (h : W.Tree x) (hp : Pref p x) (ne : p ≠ x) :
    m.M.le (W.neg p) (W.pos p) := by
  have cl := clean_pref h.clean hp
  refine m.R.le_of_not_lt (fun e => h.before p hp ne ?_)
  exact radix_gap (W.pos_radix cl) (W.neg_radix cl) e

theorem Tree.drop (h : W.Tree x) : m.R.LT (W.pos x) (W.neg x) := by
  rw [h.sum]
  have t := (m.R.mul_lt_left _ _ _ (W.pos_radix h.clean).1.1).mpr
    ((m.R.lt_emb 1 16).mpr (by decide))
  rw [m.R.mul_one] at t
  exact t

theorem Tree.ne (h : W.Tree x) : x ≠ (S).empty := by
  intro e
  have ht := h.drop
  rw [e,W.pos_empty,W.neg_empty] at ht
  exact ht (m.R.refl _)

theorem tree_iff (W : Weight m) (x : m.R.Word) :
    W.Tree x ↔ (S).clean x ∧ W.neg x = m.R.mulFn (W.pos x) (m.R.emb 16) ∧
      ∀ p, Pref p x → p ≠ x → m.M.le (W.neg p) (W.pos p) := by
  constructor
  · exact fun h => ⟨h.clean,h.sum,fun _ => h.before_le⟩
  rintro ⟨hc,he,h⟩
  refine ⟨hc,he,?_⟩
  intro p hp ne
  have ht := (m.R.mul_lt_left _ _ _ (W.pos_radix (clean_pref hc hp)).1.1).mpr
    ((m.R.lt_emb 1 16).mpr (by decide))
  rw [m.R.mul_one] at ht
  exact m.R.lt_of_le_of_lt (h p hp ne) ht

/-- The arity equation exactly offsets the test for the remaining children. -/
private theorem shift {j : Nat} (hx : (S).clean x) (hy : (S).clean y)
    (he : m.R.mulFn (W.neg x) (m.R.emb (16^n)) = m.R.mulFn (W.pos x) (m.R.emb (16^j))) :
    m.R.mulFn (W.pos (x ⋄ y)) (m.R.emb (16^j)) =
      m.R.mulFn (W.neg x) (m.R.mulFn (W.pos y) (m.R.emb (16^n))) := by
  rw [W.pos_cat hx hy,m.R.mul_assoc,m.R.mul_comm (W.pos y),
    ← m.R.mul_assoc,← he,m.R.mul_assoc,m.R.mul_comm (m.R.emb (16^n))]

private theorem translate {j : Nat} (hx : (S).clean x) (hy : (S).clean y)
    (he : m.R.mulFn (W.neg x) (m.R.emb (16^n)) = m.R.mulFn (W.pos x) (m.R.emb (16^j))) :
    (W.neg (x ⋄ y) = m.R.mulFn (W.pos (x ⋄ y)) (m.R.emb (16^j)) ↔
       W.neg y = m.R.mulFn (W.pos y) (m.R.emb (16^n))) ∧
    (m.R.LT (W.neg (x ⋄ y)) (m.R.mulFn (W.pos (x ⋄ y)) (m.R.emb (16^j))) ↔
      m.R.LT (W.neg y) (m.R.mulFn (W.pos y) (m.R.emb (16^n)))) := by
  rw [W.neg_cat hx hy,shift hx hy he,m.R.mul_lt_left _ _ _ (W.neg_radix hx).1.1]
  exact ⟨⟨m.R.mul_left_cancel (W.neg_radix hx).1.1,congrArg _⟩,Iff.rfl⟩

private theorem forward {j : Nat} (hx : (S).clean x) (hy : W.Forest y n)
    (he : m.R.mulFn (W.neg x) (m.R.emb (16^n)) = m.R.mulFn (W.pos x) (m.R.emb (16^j)))
    (before : ∀ p, Pref p x → p ≠ x → m.R.LT (W.neg p) (m.R.mulFn (W.pos p) (m.R.emb (16^j)))) :
    W.Forest (x ⋄ y) j := by
  refine ⟨(S).clean_cat hx hy.clean,(translate hx hy.clean he).1.mpr hy.sum,?_⟩
  intro p hp ne
  rcases pref_join hp ne with ⟨h,e⟩|⟨u,rfl,h,e⟩
  · exact before p h e
  · exact (translate hx (clean_pref hy.clean h) he).2.mpr (hy.before u h e)

private theorem backward {j : Nat} (h : W.Forest (x ⋄ y) j)
    (he : m.R.mulFn (W.neg x) (m.R.emb (16^n)) = m.R.mulFn (W.pos x) (m.R.emb (16^j))) :
    W.Forest y n := by
  obtain ⟨hx,hy⟩ := clean_parts h.clean
  refine ⟨hy,(translate hx hy he).1.mp h.sum,?_⟩
  intro p hp ne
  apply (translate hx (clean_pref hy hp) he).2.mp
  obtain ⟨u,rfl⟩ := hp
  exact h.before _ ⟨u,(assoc ..).symm⟩ (fun e => ne ((S).leftCancel e))

private theorem offset (h : W.Forest x k) (n : Nat) :
    m.R.mulFn (W.neg x) (m.R.emb (16^n)) = m.R.mulFn (W.pos x) (m.R.emb (16^(k+n))) := by
  rw [h.sum,m.R.mul_assoc,m.R.mul_emb,Nat.pow_add]

theorem Forest.append (hx : W.Forest x k) (hy : W.Forest y n) :
    W.Forest (x ⋄ y) (k+n) := by
  apply forward hx.clean hy (offset hx n)
  intro p hp ne
  apply m.R.lt_of_lt_of_le (hx.before p hp ne)
  apply m.R.mul_le_mul_left
  apply (m.R.le _ _).mpr
  rw [Nat.pow_add]
  exact Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide))

theorem Forest.suffix (h : W.Forest (x ⋄ y) (k+n)) (hx : W.Forest x k) :
    W.Forest y n := backward h (offset hx n)

theorem Arity.node (hr : W.Arity r k) (h : W.Forest x k) :
    W.Tree (r ⋄ x) := by
  apply forward hr.clean h (j := 1) hr.score
  intro p hp ne
  rw [pref_one hr.one hp ne,W.neg_empty,W.pos_empty,m.R.one_mul]
  exact (m.R.lt_emb 1 16).mpr (by decide)

theorem Arity.node_iff (hr : W.Arity r k) :
    W.Tree (r ⋄ x) ↔ W.Forest x k := ⟨fun h => backward h hr.score,hr.node⟩

theorem Arity.leaf (hr : W.Arity r 0) : W.Tree r := by
  have h := hr.node (forest_empty W)
  rw [rightId] at h
  exact h

theorem Arity.unary (hr : W.Arity r 1) (hx : W.Tree x) : W.Tree (r ⋄ x) :=
  hr.node hx

theorem Arity.binary (hr : W.Arity r 2) (hx : W.Tree x) (hy : W.Tree y) :
    W.Tree (r ⋄ x ⋄ y) := hr.node (hx.append hy)

theorem Arity.ternary (hr : W.Arity r 3) (hx : W.Tree x) (hy : W.Tree y) (hp : W.Tree p) :
    W.Tree (r ⋄ x ⋄ y ⋄ p) := hr.node (hx.append (hy.append hp))

theorem Arity.max_drop (hr : W.Arity r k) : m.M.le (W.neg r)
    (m.R.mulFn (W.pos r) (m.R.emb 16)) := by
  rw [← hr.score]
  exact m.R.le_mul_of_pos_right _ ((m.R.lt_emb ..).mpr (Nat.pow_pos (by decide)))

/-- The only one-symbol constraint used to find a subtree boundary. -/
def UnitDrop (W : Weight m) := ∀ r, One r → (S).clean r →
    m.M.le (W.neg r) (m.R.mulFn (W.pos r) (m.R.emb 16))

theorem tree_of_first_drop (hd : W.UnitDrop) (hx : (S).clean x)
    (hlt : m.R.LT (W.pos x) (W.neg x))
    (no : ∀ p, Pref p x → p ≠ x → m.M.le (W.neg p) (W.pos p)) : W.Tree x := by
  refine (tree_iff _ _).mpr ⟨hx,m.R.antisymm ?_
    (radix_gap (W.pos_radix hx) (W.neg_radix hx) hlt),no⟩
  have ne : x ≠ (S).empty := by
    intro e
    rw [e,W.pos_empty,W.neg_empty] at hlt
    exact hlt (m.R.refl _)
  obtain ⟨u,r,rfl,hr⟩ := last ne
  obtain ⟨hu,hc⟩ := clean_parts hx
  have hn := no u ⟨r,rfl⟩ (fun e => m.R.ne_of_lt (shorter u hr) (congrArg Word.scale e))
  rw [W.neg_cat hu hc,W.pos_cat hu hc,m.R.mul_assoc]
  exact m.R.mul_le_mul hn (hd r hr hc)

/-- A one-dimensional minimization, supplied from bounded arithmetic. -/
def Minimum (W : Weight m) := ∀ x, (S).clean x → m.R.LT (W.pos x) (W.neg x) →
  ∃ p, Pref p x ∧ m.R.LT (W.pos p) (W.neg p) ∧
    ∀ q, Pref q x → m.R.LT (W.pos q) (W.neg q) → m.M.le p.scale q.scale

theorem first_tree (hd : W.UnitDrop) (hmin : W.Minimum) (hx : (S).clean x)
    (hlt : m.R.LT (W.pos x) (W.neg x)) : ∃ p, Pref p x ∧ W.Tree p := by
  obtain ⟨p,hp,hltp,lo⟩ := hmin x hx hlt
  refine ⟨p,hp,tree_of_first_drop hd (clean_pref hx hp) hltp ?_⟩
  intro q hq ne
  refine m.R.le_of_not_lt (fun h => ne (hq.eq (m.R.antisymm hq.le (lo _ ?_ h))))
  obtain ⟨u,rfl⟩ := hp
  exact hq.extend _

theorem Forest.split (h : W.Forest x (1+n)) (hd : W.UnitDrop) (hmin : W.Minimum) :
    ∃ a b, x = a ⋄ b ∧ W.Tree a ∧ W.Forest b n := by
  have lt : m.R.LT (W.pos x) (W.neg x) := by
    rw [h.sum]
    have hl : 1 < 16^(1+n) := by
      rw [Nat.pow_add]
      have hp := Nat.pow_pos (a := 16) (n := n) (by decide)
      omega
    have ht := (m.R.mul_lt_left _ _ _ (W.pos_radix h.clean).1.1).mpr
      ((m.R.lt_emb ..).mpr hl)
    rw [m.R.mul_one] at ht
    exact ht
  obtain ⟨a,⟨b,rfl⟩,ha⟩ := first_tree hd hmin h.clean lt
  exact ⟨a,b,rfl,ha,h.suffix ha⟩

theorem Arity.binary_iff (hr : W.Arity r 2) (hd : W.UnitDrop) (hmin : W.Minimum) :
    W.Tree (r ⋄ x) ↔ ∃ a b, x = a ⋄ b ∧ W.Tree a ∧ W.Tree b := by
  constructor
  · exact fun h => ((hr.node_iff.mp h) : W.Forest x (1+1)).split hd hmin
  · rintro ⟨a,b,rfl,ha,hb⟩
    exact hr.binary ha hb

theorem Arity.ternary_iff (hr : W.Arity r 3) (hd : W.UnitDrop) (hmin : W.Minimum) :
    W.Tree (r ⋄ x) ↔ ∃ a b c, x = a ⋄ b ⋄ c ∧ W.Tree a ∧ W.Tree b ∧ W.Tree c := by
  constructor
  · intro h
    obtain ⟨a,t,rfl,ha,ht⟩ := Forest.split (n := 1+1) (hr.node_iff.mp h) hd hmin
    obtain ⟨b,c,rfl,hb,hc⟩ := Forest.split (n := 1) ht hd hmin
    exact ⟨a,b,c,rfl,ha,hb,hc⟩
  · rintro ⟨a,b,c,rfl,ha,hb,hc⟩
    exact hr.ternary ha hb hc

end Weight
end SIT.Scan

import SIT.SharpSyntax
import SIT.SharpSearch

/-!
# Least prefix with a negative arity balance

The three complete count tapes are parameters of the sharp induction.
Only the position and its three small count values are quantified.
-/
namespace SIT.Sharp
noncomputable section
open Semantics.RingOps
namespace Weight
variable {m : World} {W : Weight m} {x y p q r a b : m.R.Word} {k n : Nat}
local notation "S" => m.stream
theorem Arity.max_drop (hr : W.Arity r k) : m.M.le (W.neg r)
    (m.R.addFn (W.pos r) (m.R.emb 1)) := by
  rw [← hr.score]
  exact m.R.le_add_right _ _

/-- The only one-symbol constraint used to find a subtree boundary. -/
def UnitDrop (W : Weight m) := ∀ r, One r → (S).clean r →
    m.M.le (W.neg r) (m.R.addFn (W.pos r) (m.R.emb 1))

theorem tree_of_first_drop (hd : W.UnitDrop) (hx : (S).clean x)
    (hlt : m.R.LT (W.pos x) (W.neg x))
    (no : ∀ p, Pref p x → p ≠ x → m.M.le (W.neg p) (W.pos p)) : W.Tree x := by
  refine (tree_iff _ _).mpr ⟨hx,m.R.antisymm ?_
    (m.R.discrete hlt),no⟩
  have ne : x ≠ (S).empty := by
    intro e
    rw [e,W.pos_empty,W.neg_empty] at hlt
    exact hlt (m.R.refl _)
  obtain ⟨u,r,rfl,hr⟩ := last ne
  obtain ⟨hu,hc⟩ := clean_parts hx
  have hn := no u ⟨r,rfl⟩ (fun e => m.R.ne_of_lt (shorter u hr) (congrArg Word.scale e))
  rw [W.neg_cat hu hc,W.pos_cat hu hc,m.R.add_assoc]
  exact m.R.add_le_add hn (hd r hr hc)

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
    exact m.R.lt_add_of_pos_right _ ((m.R.lt_emb ..).mpr (by omega))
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
end
end SIT.Sharp

namespace SIT.Sharp.Grammar
open FragDef FragBuss Words Semantics
variable {m : World} {w p : m.R.Word} {ts : List Tok}
  {A B C : m.D → m.D → Prop}

def Crosses (m : World) (z : m.D) (A B C : m.D → m.D → Prop) (i : m.D) : Prop :=
  ∃ a, m.O.le a (m.O.len z) ∧ A i a ∧
  ∃ b, m.O.le b (m.O.len z) ∧ B i b ∧
  ∃ c, m.O.le c (m.O.len z) ∧ C i c ∧ ¬m.O.le c (m.O.add a b)

private theorem first_cross {n z : m.D} (small : m.O.le n (m.O.len z))
    (ha : Census.Hosted m.O A) (hb : Census.Hosted m.O B) (hc : Census.Hosted m.O C)
    (h : Crosses m z A B C n) : ∃ i, m.O.le i n ∧ Crosses m z A B C i ∧
      ∀ j, ¬m.O.le i j → ¬Crosses m z A B C j := by
  let S := base m.D
  have init : S.sat (fun _ => m.O.zero) () := trivial
  obtain ⟨Δ,r,y,_,F,g,hy,yy,dF,ey⟩ := ha (Ctx.assign init z)
  obtain ⟨Γ,s,u,_,G,k,hu,uu,dG,eu⟩ := hb hy
  obtain ⟨Θ,t,x,_,K,l,hx,xx,dK,ex⟩ := hc hu
  let Z := (Num.last m.O S).lift (g.comp (k.comp l))
  let P := fun i : Θ.X => Crosses m (r (s (t i))).2 (F (s (t i))) (G (t i)) (K i)
  have form : Pred m.O Θ.push (fun i => P i.1 i.2) := by
    have hi := Num.last m.O Θ
    unfold P Crosses
    apply (Z.lift Θ.ext).sharpEx
    intro Λ v e a va
    apply (dF (k.comp (l.comp (Θ.ext.comp e))) (hi.lift e) va).and
    apply (Z.lift (Θ.ext.comp e)).sharpEx
    intro Ξ r f b vb
    apply (dG (l.comp (Θ.ext.comp (e.comp f))) (hi.lift (e.comp f)) vb).and
    apply (Z.lift (Θ.ext.comp (e.comp f))).sharpEx
    intro Ω s o c vc
    exact (dK (Θ.ext.comp (e.comp (f.comp o))) (hi.lift (e.comp (f.comp o))) vc).and
      (vc.leS ((va.lift (f.comp o)).add (vb.lift o))).neg
  have gx : P x = Crosses m z A B C := by
    unfold P
    rw [xx,uu,yy,ey,eu,ex]
  rw [← gx] at h ⊢
  exact Sharp.least m.h (F := P) hx form small h

private theorem prefix_value (ha : Census.Hosted m.O A)
    (law : PrefixLaw m.O (m.h.size w) (Letters ts m w.raw) A)
    (hp : Pref p w) (a : m.D) (h : A (m.h.size p) a) : a = tallies.tally ts m p := by
  have l := (size_le p w).mpr hp.le
  apply (letters_test ts).eq_at (size_bound p) l ha law h
  intro i hi
  obtain ⟨u,rfl⟩ := hp
  exact letters_left ts p u hi

private theorem prefix_at (ha : Census.Hosted m.O A)
    (law : PrefixLaw m.O (m.h.size w) (Letters ts m w.raw) A)
    (hp : Pref p w) :
    m.O.le (tallies.tally ts m p) (m.O.len w.code) ∧
    A (m.h.size p) (tallies.tally ts m p) := by
  have l := (size_le p w).mpr hp.le
  obtain ⟨a,h⟩ := law.total _ l
  rw [← prefix_value ha law hp a h]
  exact ⟨m.R.trans (law.bound l h) (m.R.trans l (size_bound w)),h⟩

theorem minimum (m : World) : (tallies.weight m).Minimum := by
  intro w _ t
  have small := size_bound w
  obtain ⟨A,ha,la,_⟩ := (letters_test atLeastTwo).law w.raw small
  obtain ⟨B,hb,lb,_⟩ := (letters_test three).law w.raw small
  obtain ⟨C,hc,lc,_⟩ := (letters_test leaf).law w.raw small
  have eq (p : m.R.Word) (hp : Pref p w) :
      Crosses m w.code A B C (m.h.size p) ↔
        m.R.LT ((tallies.weight m).pos p) ((tallies.weight m).neg p) := by
    constructor
    · rintro ⟨a,_,ea,b,_,eb,c,_,ec,h⟩
      rw [prefix_value ha la hp _ ea,prefix_value hb lb hp _ eb,prefix_value hc lc hp _ ec] at h
      rw [← m.h.add_eq] at h
      exact h
    · intro lt
      have a := prefix_at ha la hp
      have b := prefix_at hb lb hp
      have c := prefix_at hc lc hp
      refine ⟨_,a.1,a.2,_,b.1,b.2,_,c.1,c.2,?_⟩
      rw [← m.h.add_eq]
      exact lt
  obtain ⟨i,li,ci,prev⟩ := first_cross (m := m) small ha hb hc ((eq _ (.refl w)).mpr t)
  obtain ⟨p,r,er,rfl⟩ := size_cut w li
  exact ⟨p,⟨r,er⟩,(eq p ⟨r,er⟩).mp ci,
    fun q hq lt => (size_le p q).mp (Classical.byContradiction
      fun n => prev _ n ((eq q hq).mpr lt))⟩

theorem unitDrop (m : World) : (tallies.weight m).UnitDrop := by
  intro w hw _
  obtain ⟨_,_,law,v⟩ := (letters_test leaf).law w.raw (size_bound w)
  have eq : m.h.size w = m.R.emb 1 :=
    ((size_eq w (m.R.word [.tick])).mpr hw).trans (size_token m _)
  have hn := law.bound (m.R.refl _) v
  exact m.R.trans hn (eq.symm ▸ m.R.le_add_left _ _)

end SIT.Sharp.Grammar

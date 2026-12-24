import Rank.Honest

/-!
# Concrete tape indices and the exact p to the eighth cap
-/

namespace Rank.Print

open SIT SIT.FragBuss SIT.FragDef SIT.Semantics SIT.Words Blocks.Parser Blocks.Plain Rank.Engine
open scoped SIT.Sharp
noncomputable section
variable {m : Engine} {h : m.Upper} {w v x y z a b p : Text h} {i j k d n : m.X} {s u t : m.Pos} {r : m.Page} {c : Channel} {U : Theory} {d : Tok} {R : Rating h U} {L : Marks w} {I : m.Source}


def load (mask : m.X) (D : Directory m) (P : Ideal R w) : ℕ → m.X
  | 0 => mask
  | 1 => D.rows .branch
  | 2 => D.groups .branch
  | 3 => D.pages .branch
  | 4 => D.rows .extra
  | 5 => D.groups .extra
  | 6 => D.pages .extra
  | 7 => D.rows .leaf
  | 8 => D.groups .leaf
  | 9 => D.pages .leaf
  | 10 => D.rows .line
  | 11 => D.groups .line
  | 12 => D.pages .line
  | i+13 => P.tape (i%2 == 0) (i/2)

theorem assigned (mask : m.X) (D : Directory m) (P : Ideal R w)
    (eq : ∀ i, i < U.count → I.tapes i = load mask D P i) :
    I.mask = mask ∧ D.loaded I ∧ ∀ e k, k ≤ U.level → I.state e k = P.tape e k := by
  refine ⟨eq 0 (by simp [Theory.count]),?_,?_⟩
  · intro c
    rw [Input.table,Input.groups,Input.pages]
    have b := Input.table_below U c
    rw [eq _ (by omega),eq _ (by omega),eq _ b]
    cases c <;> exact ⟨rfl,rfl,rfl⟩
  · intro e k l
    rw [Input.state,eq _ (Input.state_below U e k l),show 13+2*k+(!e).toNat =
      (2*k+(!e).toNat)+13 by omega,load]
    have x : (2*k+(!e).toNat)/2=k := by cases e <;> simp; omega
    have y : ((2*k+(!e).toNat)%2 == 0) = e := by
      cases e <;> simp
    rw [x,y]

theorem load_bound (q : m.R.len i ≤ size w) (D : Directory m) (P : Ideal R w)
    (p : D.size (size w)) (j : ℕ) :
    m.R.len (load i D P j) ≤ 32 * size w := by
  have b : size w ≤ 32 * size w := by counting [nn (size w)]
  match j with
  | 0 => exact q.trans b
  | 1 => exact (p _).1
  | 2 => exact (p _).2.1
  | 3 => exact (p _).2.2
  | 4 => exact (p _).1
  | 5 => exact (p _).2.1
  | 6 => exact (p _).2.2
  | 7 => exact (p _).1
  | 8 => exact (p _).2.1
  | 9 => exact (p _).2.2
  | 10 => exact (p _).1
  | 11 => exact (p _).2.1
  | 12 => exact (p _).2.2
  | _+13 => exact (P.bound _ _).trans b

theorem limits (q : m.R.len I.mask ≤ size w) (D : Directory m) (P : Ideal R w)
    (d : D.size (size w)) (a : D.loaded I) (f : ∀ e k, k ≤ U.level → I.state e k = P.tape e k) :
    I.sizeLimits U (size w) := by
  rw [Input.sizeLimits,all_cons,all_cons,all_cons,all_nil,lle,allL,allL]
  refine ⟨q,?_,?_,trivial⟩
  · intro c _
    rw [allL,(a c).1,(a c).2.1,(a c).2.2]
    simp only [lle,scaleL,Nat.cast_ofNat,List.forall_mem_cons,List.not_mem_nil,
      false_implies,implies_true,and_true]
    exact d c
  · intro k b
    rw [allL]
    intro e _
    rw [lle,f e k (Nat.le_of_lt_succ (List.mem_range.mp b))]
    exact P.bound e k

theorem cap (w : Text h) (a : m.X) :
    32*size w < m.R.len (m.R.eval (Blocks.pair w.code a) Blocks.tapeCap) := by
  let x : m.X := w.code
  have z : m.R.len x = 4*size w+1 := word_len _
  have y : 0 < x := lreflect (by rw [lzero,z]; counting [nn (size w)])
  have t := mul_pos y y
  have u := mul_pos t t
  change 32*size w < m.R.len (x*x*(x*x)*(x*x*(x*x)))
  counting [lprod_lower y y,lprod_lower t t,lprod_lower u u]


end
end Rank.Print


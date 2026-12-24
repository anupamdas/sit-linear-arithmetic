import Rank.Row

/-!
# Forcing the literal export of a long parsed block

The argument uses only the line counter tape, with a variable origin.
Every member of the sparse substructure is eligible to be a witness.
-/

namespace Rank
open SIT SIT.FragBuss
variable {K D : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  {A : Binary K} {G : Grid A} {T : Trail A} {P : List Fm} {R : Ops D}
  {a w m n r z : K}

structure Long (G : Grid A) (T : Trail A) (m w : K) : Prop where
  sized : T.Sized G
  lower : A.P (16*A.P T.h) ≤ 2*m
  upper : ∃ c : ℕ, 16*A.P T.h ≤ G.L+(c:K)
  width : Modest G.L w
  wp : 1 ≤ w

namespace Long

theorem slow (s : Long G T m w) (l : Unlimited G.L) : G.Slow (T.h*w) := by
  obtain ⟨c,u⟩ := s.upper
  have e : T.h ≤ A.P T.h := by
    simpa only [Nat.cast_one,one_mul] using
      (A.dominates T.hz T.deep (Modest.base _) 1).le
  have b : Modest G.L T.h :=
    ((Modest.base _).add (Modest.num c G.nl)).mono (by linarith [T.deep.pos])
  exact (Grid.Slow.of_modest l b T.deep.pos.le).mul
    (Grid.Slow.of_modest l s.width (zero_le_one.trans s.wp)) l

theorem above (s : Long G T m w) (L : Atlas G P) :
    G.Beyond (T.h*(w*T.final)) G.R := by
  obtain ⟨j,v,b,u⟩ := L.page
  obtain ⟨c,t⟩ := s.upper
  rw [←mul_assoc]
  exact (Trail.depth_top j v b u c t s.sized).enlarge L.huge T.fp.le (s.slow L.huge)

theorem ge (s : Long G T m w) : T.final ≤ T.h*(w*T.final) :=
  (le_mul_of_one_le_left T.fp.le s.wp).trans
    (le_mul_of_one_le_left (mul_nonneg (zero_le_one.trans s.wp) T.fp.le) T.deep.big.le)

theorem fine (s : Long G T m w) : Tiny (T.h*(w*T.final)) (2*(w*T.final)) := by
  intro k
  have u := T.deep (k*2)
  rw [Nat.cast_mul,Nat.cast_ofNat] at u
  have e := mul_pos (zero_lt_one.trans_le s.wp) T.fp
  rw [abs_of_pos (mul_pos (by norm_num) e),←mul_assoc]
  exact mul_lt_mul_of_pos_right u e

end Long

namespace Face
variable {V : Face A R} {x : D}

theorem find_source (L : Atlas G P) (s : Long G T m w)
    (h : V.present G x) (row : Row A (V.val x) a T.final w T.h) :
    ∃ U, L.sources U ∧ T.h = U.h ∧ T.seed L.d = U.seed L.d := by
  have ti := (s.sized.depth.more s.ge).tiny L.huge le_rfl
  obtain ⟨b,hb,le,gt⟩ := net_near L.scales ti s.fine h (V.row_net row s.wp) (s.above L)
  obtain ⟨U,u,rfl⟩ := (L.from_keys _).mp hb
  refine ⟨U,u,Trail.seed_force s.sized (L.sized u) ?_ (fun e => le (e.more s.ge)) L.d⟩
  intro g
  apply gt
  rw [←mul_assoc]
  exact g.enlarge L.huge T.fp.le (s.slow L.huge)

theorem long_export (L : Atlas G P) (s : Long G T m w)
    (h : V.present G x) (row : Row A (V.val x) a T.final w T.h)
    (e : Last T z n r) :
    G.n < 2*m ∧ ∃ b ∈ P, z = ((SIT.Words.code b):K) := by
  obtain ⟨U,u,eq,seed⟩ := find_source L s h row
  obtain ⟨b,f,p⟩ := L.exports U u (by
    have v := T.seed_zero L.depth
    rw [seed,U.seed_zero L.depth] at v
    exact (Option.some.inj v).trans e.leading)
  rw [← seed] at p
  refine ⟨G.limit.trans_le ?_,b,f,e.literal p⟩
  rw [L.exact_depth U u,←eq]
  exact s.lower

end Face
end Rank


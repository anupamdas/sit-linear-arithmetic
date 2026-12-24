import Rank.Reading

/-!
# Total length left after the long blocks have been removed

The function f counts the tokens retained up to a cut. Only the two
inequalities below are needed. The induction argument is on a standard
multiple bounding the length of a word in the sparse model. Neither
the segment count nor any individual length serves as a Lean natural.
-/

namespace Rank
open SIT SIT.FragBuss
variable {K D : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  {A : Binary K} {G : Grid A} {P : List Fm} {R : Ops D}
  {N u d a b : K} {V : Face A R} {Q : Partition A} {f : K → K}

structure Tally (Q : Partition A) (N : K) (f : K → K) : Prop where
  zero : f 0 = 0
  charge : ∀ i j, Q.cut i → Q.cut j → i ≤ j → f j-f i ≤ j-i
  skip : ∀ i j z, Q.seg i j z → N ≤ j-i → f j = f i

theorem Tally.range (t : Tally Q N f)
    (long : LongEnough Q N G.n)
    (runs : ∀ i j, Q.cut i → Q.cut j → OnlyShort Q N i j → Modest G.L (j-i))
    (l : Q.cut a) (h : Q.cut b) (o : a ≤ b)
    (k : ℕ) (p : 2*(b-a) ≤ (k:K)*G.n) : Modest G.L (f b-f a) := by
  induction k generalizing a b with
  | zero =>
    rw [Nat.cast_zero,zero_mul] at p
    have e : b = a := by linarith
    rw [e,sub_self]
    exact Modest.zero _
  | succ k ih =>
    by_cases y : OnlyShort Q N a b
    · exact (runs _ _ l h y).mono (t.charge a b l h o)
    have e : ∃ i j z, Q.seg i j z ∧ a ≤ i ∧ j ≤ b ∧ N ≤ j-i := by
      by_contra ne
      exact y (fun i j z s u v => lt_of_not_ge fun q => ne ⟨i,j,z,s,u,v,q⟩)
    obtain ⟨i,j,z,s,x,y,g⟩ := e
    have c := long _ _ _ s g
    obtain ⟨li,rj,_⟩ := Q.ends _ _ _ s
    rw [Nat.cast_succ,add_mul,one_mul] at p
    have left := ih l li x (by linarith)
    have right := ih rj h y (by linarith)
    exact (left.add right).mono (by linarith [t.skip i j z s g])

theorem Present.remainder {w : Reading V Q} (r : Present G w)
    (L : Atlas G P) (q : Threshold G N u)
    (c : Ceiling Q N d) (t : Tally Q N f) :
    Exports Q N P ∧ Modest u (f Q.total) := by
  obtain ⟨e,s⟩ := r.long L q
  obtain ⟨k,z⟩ := r.fit
  have h := t.range (G := G) s (fun _ _ => r.run L q c)
    Q.left Q.right Q.pos.le (2*k) (by rw [Nat.cast_mul,Nat.cast_ofNat]; linarith)
  rw [t.zero,sub_zero] at h
  exact ⟨e,h.trans q.big⟩

end Rank


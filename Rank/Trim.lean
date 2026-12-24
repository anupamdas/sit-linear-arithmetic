import Rank.TrimSlots
import Rank.TrimAssemble

/-!
# Finite pruning of the actual half-induction schemes

All occurrences of the same hole are handled by a single function.
The ordinary literal axioms are fixed by the nonstandard cutoff. For a
schematic axiom we use the sites of its finite diagram, including every
fixed constructor of the induction pattern.
-/
namespace Rank.Warp.Trim

open SIT SIT.FragBuss SIT.FragDef SIT.Semantics SIT.Words Rank.Engine Rank.Print
open scoped SIT.Sharp
noncomputable section
variable {m : Engine} [Engine.Wide m] {x y z a b c p w : T m} {t n : m.X}
  {xs ys : List (T m)} {f : T m → T m}

open Sharp.Mark Sharp.Grammar
open Sharp.Recast.Axiom (Env Scheme)
open Sharp.Recast.Axiom.Term (Kind)

variable {u v w' : Bool} {δ : Tok} {ρ : Env (W0 m)} {τ : Sharp.Recast.Axiom.Term}

namespace Solved
variable (r : Solved t p f)
include r

open Sharp.Recast.Axiom.Term (valid subs level flag eval kind)
theorem diagram (g : τ.valid) (h : τ.checks ρ)
    (u : ∀ i ∈ τ.subs, 0 < i.level → Marked p (i.eval ρ)) :
    action f τ.flag (τ.eval ρ) = τ.eval (image f ρ) := by
  induction τ with
  | name | arg | lit | matrix => rfl
  | one d x ih =>
    simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at g
    simp only [subs,List.forall_mem_cons] at u
    have z := r.slot1 (δ := d) g.1.2 (kind g.2 h) (u.1 (Nat.succ_pos _))
    rw [ih g.2 h u.2] at z
    exact z
  | two d x y ih jh =>
    simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at g
    simp only [subs,List.forall_mem_cons,List.forall_mem_append] at u
    have z := r.slot2 (δ := d) g.1.1.2 (kind g.1.2 h.1) (kind g.2 h.2) (u.1 (Nat.succ_pos _))
    rw [ih g.1.2 h.1 u.2.1,jh g.2 h.2 u.2.2] at z
    exact z
  | three d x y z ih jh kh =>
    simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at g
    simp only [subs,List.forall_mem_cons,List.forall_mem_append] at u
    have q := r.slot3 (δ := d) g.1.1.1.2 (kind g.1.1.2 h.1) (kind g.1.2 h.2.1)
      (kind g.2 h.2.2) (u.1 (Nat.succ_pos _))
    rw [ih g.1.1.2 h.1 u.2.1.1,jh g.1.2 h.2.1 u.2.1.2,kh g.2 h.2.2 u.2.2] at q
    exact q

theorem ax (big : Large t) (e : ∀ x, has p x ↔ x ∈ xs) (a : has p x) (h : (lab m).ax x) :
    (lab m).ax (f x) := by
  obtain ⟨_,good,cover⟩ := Sharp.Recast.Axiom.schemes
  rcases cover (m := W0 m) h with ⟨B,_,rfl⟩|⟨s,u,ρ,g,l,rfl⟩
  · have b : size (std m B) ≤ t := by rw [std,sw]; exact (big _).le
    rwa [r.small b]
  have ok := good s u
  have v := r.diagram ok.1 g (fun i j k => Or.inl
    ((Sharp.Recast.Axiom.Term.sites ok g (Nat.le_refl 14) a i j).1.2.2 k))
  rw [ok.2.1] at v
  change f (s.root.eval ρ) = _ at v
  rw [v]
  exact ok.2.2.2.2 _ (r.checks e g) (fun d hd => l d hd)

end Solved

theorem prune (big : Large t) (xs : List (T m)) (h : ∀ x ∈ xs, Formed x ∧ size x ≤ n) :
    ∃ ys f, ys.length ≤ cap * xs.length ∧ Result t n xs ys f := by
  obtain ⟨p,_,e⟩ := pack (xs := xs) (fun x u => (h x u).1)
  obtain ⟨f,r⟩ := solve t e
  have mark {x : T m} (a : x ∈ xs) : Marked p x := Or.inl (root 14 ((e x).mpr a))
  refine ⟨pool t xs,f,pool_length t xs,fun _ a => pool_small a,fun {_} b => r.small b,
    fun {x} => r.forms e x,?_,fun {x} a => r.ax big e ((e x).mpr a),
    fun {_ _} a => r.imp (mark a),fun {_ _} a => r.all (mark a)⟩
  intro x a
  exact r.built e x (.inl (mark a)) (h x a).1 (h x a).2


end
end Rank.Warp.Trim

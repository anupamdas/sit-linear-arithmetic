import Blocks.Compiler
import Blocks.Trace

/-!
# A single bounded proof test in both languages

A pair of inputs p,a is placed at functional variables 0 and 1. In the
old diagonal construction the same inputs occupy relational variables
3 and 2. The compiler works uniformly on the common finite basis.
-/
namespace Blocks
open SIT SIT.FragBuss SIT.FragPresentation SIT.FragLengthGraph SIT.Semantics SIT.Form
open SIT.FragU (close close_wf close_fresh place env cleanLength)
open SIT.FragModal (TestAt sat_test sat_box)

variable {D : Type} {R : Ops D} {a : Fm} {f : Formula} {t : Graph.Test}

def pair (x y : D) : Val D := fun i => if i = 0 then x else y

theorem pair_map {X : Type} (g : D → X) (x y : D) :
    g ∘ pair x y = pair (g x) (g y) := by
  funext i; by_cases h : i = 0 <;> simp [pair,h]

def Reads (f : Formula) (a : Fm) : Prop :=
  ∀ (m : World) (σ : Val m.D), m.M.sat σ a ↔ m.O.sat (pair (σ 3) (σ 2)) f

theorem Reads.close_all (h : Reads f a) (l : List Nat) : Reads f (close l a) := by
  induction l with
  | nil => exact h
  | cons i l ih =>
    rw [close]
    split
    · exact ih
    · rename_i e
      have hi := not_or.mp e
      intro m σ
      simp only [Str.sat,ih m,set_other (Ne.symm hi.1),set_other (Ne.symm hi.2)]
      exact ⟨fun g => g (σ i),fun g _ => g⟩

theorem Reads.placed (h : ∀ (m : World) (σ : Val m.D),
    m.M.sat σ a ↔ m.O.sat (σ ∘ env) f) : Reads f (place a) := by
  intro m σ
  have e (τ : Val m.D) : τ ∘ env = pair (τ 5) (τ 6) := by
    funext i; by_cases q : i = 0 <;> simp [env,pair,q]
  simp only [place,Form.eq,Str.sat,Str.atomic,h m,e,set_self,set_other (by decide : 3 ≠ 5),
    set_other (by decide : 2 ≠ 5),set_other (by decide : 2 ≠ 6),set_other (by decide : 5 ≠ 6)]
  exact ⟨fun g => g _ rfl _ rfl,by rintro g _ rfl _ rfl; exact g⟩

theorem represent (hb : f.bounded = true) : ∃ t : Graph.Test, Reads f t.check := by
  have e : Below 7 env := by
    refine ⟨by decide,?_⟩
    intro i
    unfold env
    split <;> decide
  obtain ⟨a,_,wa,_,v⟩ := Compiler.compile cleanLength (fun m => m.hl) f hb e
  have w : (place a).WF := ⟨trivial,trivial,wa⟩
  refine ⟨⟨_,close_wf w (place a).vars,?_⟩,(Reads.placed v).close_all _⟩
  intro i hi hj
  apply close_fresh hi hj
  exact Classical.or_iff_not_imp_left.mpr Form.fresh_of_not_mem_vars

abbrev B (t : Graph.Test) : Fm → Fm := (SIT.Fixed.withChecker t).box
abbrev G (t : Graph.Test) : Fm := (SIT.Fixed.withChecker t).G

theorem B_wf (t : Graph.Test) (a : Fm) : (B t a).WF :=
  ((SIT.Fixed.withChecker t).wellFormed.box a).1

theorem B_closed (t : Graph.Test) (a : Fm) (i : Nat) : (B t a).Fresh i :=
  ((SIT.Fixed.withChecker t).wellFormed.box a).2 i

theorem G_wf (t : Graph.Test) : (G t).WF :=
  (SIT.Fixed.withChecker t).wellFormed.fixed.1

theorem G_closed (t : Graph.Test) (i : Nat) : (G t).Fresh i :=
  (SIT.Fixed.withChecker t).wellFormed.fixed.2 i

theorem Reads.test (h : Reads f t.check) (m : World) (x y : m.D) :
    TestAt t m.M x y ↔ m.O.sat (pair x y) f := by
  let σ : Val m.D := fun i => if i = 3 then x else y
  exact (sat_test t m.M σ).symm.trans (h m σ)

theorem Reads.box (h : Reads f t.check) (m : World) (a : Fm) (σ : Val m.D) :
    m.M.sat σ (B t a) ↔ ∃ p, m.O.sat (pair p (m.std.emb (Words.code a))) f :=
  (sat_box m.std t a σ).trans (exists_congr fun p => h.test m p _)

theorem Reads.nat (h : Reads f t.check) (a : Fm) (σ : Val Nat) :
    FragBuss.standard.graphs.sat σ (B t a) ↔
      ∃ p : Nat, FragBuss.standard.sat (pair p (Words.code a)) f := by
  have e := h.box natural a σ
  rw [Ground.nat_id natural.std] at e
  exact e

theorem Reads.numeral (h : Reads f t.check) (hb : f.bounded = true) (m : World) (p a : Nat) :
    TestAt t m.M (m.std.emb p) (m.std.emb a) ↔ FragBuss.standard.sat (pair p a) f := by
  rw [h.test,← pair_map]
  exact Ground.bounded m.h m.std hb _

theorem Reads.reflect (h : Reads f t.check) (hb : f.bounded = true)
    (ha : FragBuss.standard.graphs.Valid (B t a)) : Proves S (B t a) := by
  obtain ⟨p,hp⟩ := (h.nat _ _).mp (ha (fun _ => 0))
  apply complete (B_wf _ _)
  intro D _ M hm σ
  obtain ⟨R,rfl,b,hl,_⟩ := expansion.mp hm
  let m : World := ⟨D,R,b,hl⟩
  exact (sat_box m.std t _ _).mpr ⟨_,(h.numeral hb m p _).mpr hp⟩

end Blocks


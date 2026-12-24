import Rank.Scale

/-!
# Short proofs, modus ponens and a uniform bound by minimization
-/

namespace Rank.Gap

open SIT SIT.FragBuss SIT.FragDef SIT.Semantics SIT.Words Blocks.Parser Blocks.Plain Rank.Engine Rank.Print Rank.Warp
open scoped SIT.Sharp
noncomputable section
variable {m : Engine} [Engine.Wide m] {s n i j k x y z u v a b d : m.X} {w p q r t : T m}


def Budget (b : m.X) (u : T m) := ∃ w, size w ≤ b ∧ proves w u
def Brief (s : m.X) (u : T m) := ∃ w, Tiny s (size w) ∧ proves w u

theorem Budget.mono (g : Budget x p) (h : x ≤ y) : Budget y p :=
  let ⟨w,d,t⟩ := g; ⟨w,d.trans h,t⟩

theorem Budget.brief (g : Budget x p) (h : Tiny s x) : Brief s p :=
  let ⟨w,d,t⟩ := g; ⟨w,h.mono d,t⟩

theorem Budget.limit (g : Budget x p) : Print.size p ≤ x :=
  let ⟨_,d,t⟩ := g; (member_size (conclusion t)).trans d

theorem Brief.formed (g : Brief s p) : Formed p :=
  let ⟨_,_,t⟩ := g; member_form t.1 (conclusion t)

theorem Brief.limit (g : Brief s p) : Tiny s (Print.size p) :=
  let ⟨_,d,t⟩ := g; d.mono (member_size (conclusion t))

theorem Brief.budget (g : Brief s p) : ∃ c : ℕ, Budget (twoPow (s*(c:m.X))) p := by
  obtain ⟨w,⟨c,d⟩,t⟩ := g
  exact ⟨c,w,((le_twoPow ..).mp d).le,t⟩

theorem Budget.mp (g : Budget y (im p q)) (h : Budget x p) (f : Formed q) :
    Budget (x+2*y) q := by
  have v := g.limit
  rw [im,cat,st,cat] at v
  obtain ⟨u,a,d⟩ := g
  obtain ⟨w,b,e⟩ := h
  refine ⟨snoc (u ⋄ w) q,?_,(S0 m).accept_mp (lab m) (u := p) d e f f.1.1.1⟩
  rw [snoc_len,cat]
  counting [nn (size p)]

theorem Brief.mp (g : Brief s (im p q)) (h : Brief s p) (f : Formed q) :
    Brief s q := by
  obtain ⟨u,a,d⟩ := g
  obtain ⟨w,b,e⟩ := h
  have v : Budget (size u) (im p q) := ⟨u,le_rfl,d⟩
  exact (v.mp (x := size w) ⟨w,le_rfl,e⟩ f).brief
    (by rw [two_mul]; exact b.add (a.add a))

theorem Brief.gen (g : Brief s p) (h : Large s) (i : ℕ) :
    Brief s (al (letter m i) p) := by
  have f := Sharp.Grammar.tallies.form_all (letter_name m i) g.formed
  have t := g.limit
  obtain ⟨w,b,e⟩ := g
  refine ⟨snoc w _,?_,(S0 m).accept_gen (lab m) (v := letter m i) e
    (letter_name m i) f f.1.1.1 rfl⟩
  rw [snoc_len,al,cat,st,cat,letter,sw]
  exact (b.add ((tiny_one h).add ((tiny_nat h _).add t))).add (tiny_one h)

theorem compose {A : Type} [Variables m A] [Boxed m A] {f : m.X → m.X} {g : A → m.X}
    (h : m.Dfn f) (e : m.Dfn g) : m.Dfn (fun x => f (g x)) := by
  refine Dfn.of_graph ?_ ?_
  · intro b
    obtain ⟨v,t⟩ := e.estimate b
    obtain ⟨u,w⟩ := h.estimate v
    exact ⟨u,fun x c => w _ (t x c)⟩
  apply e.lift.use (r := fun z y => f y = z.2)
  intro b
  obtain ⟨p,q,t⟩ := h.graph b
  exact ⟨_,q.pair (Local.last _) (Local.last _).lift,fun x c => t (x.2,x.1.2) ⟨c.2,c.1.2⟩⟩

theorem WD.budget {A : Type} [Variables m A] [Boxed m A] {f : A → T m} {b : A → m.X}
    (h : WD f) (e : m.Dfn b) : m.E (fun x => Budget (b x) (f x)) :=
  WD.ex e ((WD.text (Part.id m).snd.term).accept h.lift)

theorem tiny_exp (h : Large s) (d : ℕ) : Tiny s (twoPow (s*(d:m.X))) :=
  ⟨d+1,by
    rw [twoPow_len,Nat.cast_add,Nat.cast_one,mul_add,mul_one]
    exact add_le_add_left (by simpa using (h 1).le) _⟩

theorem Brief.uniform {f : m.X → T m} (h : Large s) (e : WD f)
    (g : ∀ i, i < n → Brief s (f i)) :
    ∃ c, Tiny s c ∧ ∀ i, i < n → Budget c (f i) := by
  have a : m.E (fun d => ∀ i, i < n → Budget (twoPow (s*d)) (f i)) := by
    apply Dfn.all_lt (Dfn.const n)
    apply WD.budget
    · exact compose e.code (Part.id m).snd.term
    exact ((Dfn.const s).mul (Part.id m).fst.term).twoPow
  have b : ∀ d, Large d → ∀ i, i < n → Budget (twoPow (s*d)) (f i) := by
    intro d l i k
    obtain ⟨j,r⟩ := (g i k).budget
    exact r.mono (twoPow_mono (mul_le_mul_of_nonneg_left (l j).le (nn _)))
  obtain ⟨c,t⟩ := underspill a h b
  exact ⟨_,tiny_exp h c,t⟩


end
end Rank.Gap


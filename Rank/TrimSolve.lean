import Rank.TrimPool

/-!
# Solving the finite system of constructor equations

A marked constructor depends only on strictly shorter words. No recursion on
the nonstandard length or on the parse tree of a model element is used.
-/
namespace Rank.Warp.Trim

open SIT SIT.FragBuss SIT.FragDef SIT.Semantics SIT.Words Rank.Engine Rank.Print
open scoped SIT.Sharp
noncomputable section
variable {m : Engine} [Engine.Wide m] {x y z a b c p w : T m} {t n : m.X}
  {xs ys : List (T m)} {f : T m → T m}

open Sharp.Mark Sharp.Grammar
open FragLengthGraph (lengthF)

def part (f : T m → T m) : SortOf → T m → T m
  | .form, x => f x
  | _, x => x

def expand (f : T m → T m) (q : Frame m) :=
  tok m q.tag ⋄ part f (Frame.fst q.tag) q.a ⋄ part f (Frame.snd q.tag) q.b ⋄
    part f (Frame.thd q.tag) q.c

open Classical in
def nextWord (f : T m → T m) (x : T m) :=
  if h : ∃ q : Frame m, q.Valid ∧ q.print = x then expand f h.choose else x

theorem on_frame (f : T m → T m) (q : Frame m) (h : q.Valid) :
    nextWord f q.print = expand f q := by
  have e : ∃ r : Frame m, r.Valid ∧ r.print = q.print := ⟨q,h,rfl⟩
  rw [nextWord,dif_pos e,Frame.unique e.choose_spec.1 h e.choose_spec.2]

theorem depends {g : T m → T m} (e : ∀ y, size y < size x → f y = g y) :
    nextWord f x = nextWord g x := by
  unfold nextWord
  split
  · rename_i h
    let q := h.choose
    have r : q.print = x := h.choose_spec.2
    have d (z : T m) (s : SortOf) (a : size z < size q.print) :
        part f s z = part g s z := by
      cases s
      · rfl
      · exact e z (a.trans_eq (congrArg size r))
      · rfl
    change expand f q = expand g q
    rw [expand,expand,d _ _ q.parts.1,d _ _ q.parts.2.1,d _ _ q.parts.2.2]
  rfl

def baseWord (t : m.X) (x : T m) := if size x ≤ t then x else fallback (W0 m)

open Classical in
def stage (t : m.X) (p : T m) (f : T m → T m) (x : T m) :=
  if Marked p x ∧ t < size x then nextWord f x else baseWord t x

theorem local_eq {g : T m → T m} (e : ∀ y, size y < size x → f y = g y) :
    stage t p f x = stage t p g x := by
  rw [stage,stage,depends e]

open Classical in
/-- At each step of the external induction, solve the remaining
strictly shorter dependencies and extend by one maximal word. -/
theorem finite_solve (t : m.X) (p : T m) (F : Finset (T m)) :
    ∃ f : T m → T m, ∀ x, f x = if x ∈ F then stage t p f x else baseWord t x := by
  induction F using Finset.strongInductionOn with
  | _ F ih =>
    rcases F.eq_empty_or_nonempty with rfl|u
    · exact ⟨baseWord t,fun x => by simp⟩
    obtain ⟨x,hx,maximal⟩ := F.exists_max_image size u
    obtain ⟨g,e⟩ := ih _ (Finset.erase_ssubset hx)
    let f := fun y => if y=x then stage t p g x else g y
    have agree {z : T m} (hz : z ∈ F) : stage t p f z = stage t p g z := by
      apply local_eq
      intro y a
      exact if_neg (fun r => (a.trans_le (maximal z hz)).ne (congrArg size r))
    refine ⟨f,fun y => ?_⟩
    by_cases v : y=x
    · subst y
      rw [if_pos hx,agree hx]
      exact if_pos rfl
    have u : f y = g y := if_neg v
    rw [u,e y]
    simp only [Finset.mem_erase,and_iff_right v]
    split
    · rename_i hy; exact (agree hy).symm
    rfl

def Solved (t : m.X) (p : T m) (f : T m → T m) := ∀ x, f x = stage t p f x

theorem solve (t : m.X) (e : ∀ x, has p x ↔ x ∈ xs) :
    ∃ f : T m → T m, Solved t p f := by
  classical
  obtain ⟨F,u⟩ := marks_finite e
  obtain ⟨f,v⟩ := finite_solve t p F
  refine ⟨f,fun x => ?_⟩
  rw [v x]
  split
  · rfl
  · rename_i g
    rw [stage,if_neg (fun b => g (u x b.1))]

/-- A minimal counterexample, if any, would be among the finitely many
marked spellings. -/
theorem finite_induction (e : ∀ x, has p x ↔ x ∈ xs) (P : T m → Prop)
    (base : ∀ x, ¬Marked p x → P x)
    (step : ∀ x, Marked p x → (∀ y, size y < size x → P y) → P x) :
    ∀ x, P x := by
  classical
  obtain ⟨F,u⟩ := marks_finite e
  let G := F.filter fun x => ¬P x
  have bad {x} (a : ¬P x) : Marked p x := by_contra fun b => a (base x b)
  have inside {x} (a : ¬P x) : x ∈ G := Finset.mem_filter.mpr ⟨u x (bad a),a⟩
  intro x
  by_contra b
  obtain ⟨y,h,d⟩ := G.exists_min_image size ⟨x,inside b⟩
  have g : ¬P y := (Finset.mem_filter.mp h).2
  exact g (step y (bad g) (fun z hz => by_contra fun a => hz (d z (inside a))))

end
end Rank.Warp.Trim

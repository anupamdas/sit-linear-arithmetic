import Bridge.Gather

/-!
# Unique matches for a fixed axiom diagram

An environment lists the words at *all* diagram vertices. This makes
the factors directly available as counted words. Outside the finite
diagram it returns the line itself.
-/
namespace SIT.Sharp.Recast.Axiom
open FragDef FragCheck.Pattern Words Grammar
noncomputable section
variable {m : World} {Γ : Ctx m.D} {p a b c d : m.R.Word} {s : Scheme}
    {ρ σ : Env m} {t i : Term} {k : Nat}

theorem Term.transport (h : t.checks ρ)
    (e : ∀ j ∈ t.subs, σ j = j.eval ρ) : t.checks σ ∧ t.eval σ = t.eval ρ := by
  induction t with
  | name j | arg j | matrix =>
    have r := e _ (List.mem_cons_self ..)
    simp only [eval] at r
    simp only [checks,eval,r]
    exact ⟨h,trivial⟩
  | lit => exact ⟨trivial,rfl⟩
  | one d x ih =>
    have g := ih h (fun _ hj => e _ (List.mem_cons_of_mem _ hj))
    exact ⟨g.1,by rw [eval,eval,g.2]⟩
  | two d x y ih jh =>
    simp only [subs,List.forall_mem_cons,List.forall_mem_append] at e
    obtain ⟨u,r⟩ := ih h.1 e.2.1
    obtain ⟨v,q⟩ := jh h.2 e.2.2
    exact ⟨⟨u,v⟩,by rw [eval,eval,r,q]⟩
  | three d x y z ih jh kh =>
    simp only [subs,List.forall_mem_cons,List.forall_mem_append] at e
    obtain ⟨u,r⟩ := ih h.1 e.2.1.1
    obtain ⟨v,q⟩ := jh h.2.1 e.2.1.2
    obtain ⟨w,l⟩ := kh h.2.2 e.2.2
    exact ⟨⟨u,v,w⟩,by rw [eval,eval,r,q,l]⟩

theorem Term.Kind.split {v : Bool} (h : Kind v a) (g : Kind v b) (e : a ⋄ c = b ⋄ d) :
    a = b ∧ c = d := by
  cases v
  · exact FragWord.Word.name_prefix m.ind h g e
  · change tallies.form m a at h
    exact h.prefix g e

theorem Term.determined (g : t.valid) (h : t.checks ρ) (f : t.checks σ)
    (e : t.eval ρ = t.eval σ) (hi : i ∈ t.subs) : i.eval ρ = i.eval σ := by
  induction t with
  | name | arg | lit | matrix =>
    obtain rfl := List.mem_singleton.mp hi
    exact e
  | one d x ih =>
    rcases List.mem_cons.mp hi with rfl|hi
    · exact e
    exact ih (Bool.and_eq_true _ _ |>.mp g).2 h f (m.stream.leftCancel e) hi
  | two d x y ih jh =>
    rcases List.mem_cons.mp hi with rfl|hi
    · exact e
    simp only [valid,Bool.and_eq_true] at g
    obtain ⟨u,v⟩ := (kind g.1.2 h.1).split (kind g.1.2 f.1) (m.stream.leftCancel e)
    exact (List.mem_append.mp hi).elim (ih g.1.2 h.1 f.1 u) (jh g.2 h.2 f.2 v)
  | three d x y z ih jh kh =>
    rcases List.mem_cons.mp hi with rfl|hi
    · exact e
    simp only [valid,Bool.and_eq_true] at g
    rw [eval,eval,assoc,assoc] at e
    obtain ⟨u,v⟩ := (kind g.1.1.2 h.1).split (kind g.1.1.2 f.1) (m.stream.leftCancel e)
    obtain ⟨w,l⟩ := (kind g.1.2 h.2.1).split (kind g.1.2 f.2.1) v
    rcases List.mem_append.mp hi with hi|hi
    · exact (List.mem_append.mp hi).elim (ih g.1.1.2 h.1 f.1 u) (jh g.1.2 h.2.1 f.2.1 w)
    exact kh g.2 h.2.2 f.2.2 l hi

def Hits (s : Scheme) (a : m.R.Word) (ρ : Env m) :=
  Gather s.root.subs (fun _ v => Occurs m.stream v a) a ρ ∧
  s.root.checks ρ ∧ s.sep ρ ∧ s.root.eval ρ = a ∧ ∀ i ∈ s.root.subs, ρ i = i.eval ρ

theorem Hits.unique (g : s.good) (h : Hits s a ρ) (f : Hits s a σ) : ρ=σ := by
  funext i
  by_cases z : i ∈ s.root.subs
  · rw [h.2.2.2.2 _ z,f.2.2.2.2 _ z]
    exact Term.determined g.1 h.2.1 f.2.1 (h.2.2.2.1.trans f.2.2.2.1.symm) z
  · rw [h.1.2 _ z,f.1.2 _ z]

theorem Hits.make (g : s.good) (h : s.root.checks ρ) (f : s.sep ρ)
    (line : m.stream.member p (s.root.eval ρ)) : ∃ σ, Hits s (s.root.eval ρ) σ := by
  let σ : Env m := fun i => if i ∈ s.root.subs then i.eval ρ else s.root.eval ρ
  have u : ∀ i ∈ s.root.subs, σ i = i.eval ρ := fun _ hi => if_pos hi
  obtain ⟨v,e⟩ := Term.transport h u
  refine ⟨σ,⟨?_,fun _ hi => if_neg hi⟩,v,?_,e,?_⟩
  · intro i hi
    rw [u i hi]
    obtain ⟨l,r,q⟩ := (Term.sites g h (Nat.le_refl 14) line i hi).2
    exact ⟨l,r,q⟩
  · intro j hj
    obtain ⟨l,r⟩ := g.2.2.2.1 j hj
    rw [u _ l,u _ r]
    exact f j hj
  · intro i hi
    rw [u _ hi]
    exact Term.determined g.1 h v e.symm hi

end
end SIT.Sharp.Recast.Axiom

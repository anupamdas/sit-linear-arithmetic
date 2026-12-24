import Bridge.AxiomReady

/-!
# A single ordinary output block for each schematic axiom

There are finitely many diagrams and finitely many zero flags on the
displayed variable names. Each choice gives one fixed list of ordinary
formula templates. All formulas substituted into this list come from
the actual description or name table.
-/
namespace SIT.Sharp.Recast.Axiom
variable [View]
open Syntax Words Build
open Recast.Names (Valid wrappedWord)
noncomputable section
variable {m : World} {p q : m.R.Word} {k : Nat} {W : List Nat}
    {u : Data p k W} {ρ f : Env m} {s : Scheme}

private theorem all_leaves (hw : 0 ∉ W) (proj : Projections W) (z : Term → Bool) (ts : List Term) :
    ∃ ds : List F, ∀ {m : World} {p q : m.R.Word} {k : Nat} {u : Data p k W} {ρ f : Env m},
      (∀ i ∈ ts, i.checks ρ) → (∀ i ∈ ts, i.Site p k ρ) → (∀ i, Valid (f i)) →
      (∀ i ∈ ts, Known u ρ f i) → Recast.Good q → Certified u q →
      (∀ i ∈ ts, Named W z f q i) → Recast.Good (q ⋄ block f ds) ∧
        (∀ i ∈ ts, Ready W f (q ⋄ block f ds) i.leaf) := by
  induction ts with
  | nil =>
    refine ⟨[],?_⟩
    intro m p q k u ρ f _ _ _ _ g _ _
    rw [show block f [] = m.stream.empty from rfl,rightId]
    exact ⟨g,by simp⟩
  | cons t ts ih =>
    obtain ⟨ds,d⟩ := Term.leaf_script hw proj z t
    obtain ⟨es,e⟩ := ih
    refine ⟨ds ++ es,?_⟩
    intro m p q k u ρ f h si hf hs g ct n
    rw [List.forall_mem_cons] at h si hs n
    obtain ⟨gd,rd⟩ := d h.1 si.1 hf hs.1 g ct n.1
    obtain ⟨ge,re⟩ := e h.2 si.2 hf hs.2 gd ct.append
      (fun i hi b => m.stream.member_left (n.2 i hi b))
    rw [block_append,← assoc,List.forall_mem_cons]
    exact ⟨ge,rd.append,re⟩

private theorem guards (hg : s.good) (l : ∀ i ∈ s.root.subs, Ready W f q i.leaf)
    (ne : ∀ t ∈ s.ne, Apart W f q t) : Ready W f q (s.ne.flatMap Scheme.guard) := by
  intro B hb
  obtain ⟨t,ht,hb⟩ := List.mem_flatMap.mp hb
  obtain ⟨ha,hb'⟩ := hg.2.2.2.1 t ht
  simp only [Scheme.guard,List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with rfl | rfl | rfl
  · exact l _ ha _ (List.mem_singleton_self _)
  · exact l _ hb' _ (List.mem_singleton_self _)
  rw [print_apart]
  exact ne t ht

def WorksFor (b : Script W) (z : Term → Bool) (ds : List F) :=
  ∀ {m : World} {p q : m.R.Word} {k : Nat} {u : Data p k W} {ρ f : Env m},
    14 ≤ k → m.stream.member p (b.scheme.root.eval ρ) → b.scheme.root.checks ρ →
    (∀ i, Valid (f i)) → (∀ i ∈ b.scheme.root.subs, Known u ρ f i) →
    Recast.Good q → Certified u q →
    (∀ i ∈ b.scheme.root.subs, Named W z f q i) →
    (∀ t ∈ b.scheme.ne, Apart W f q t) →
      m.stream.accept (labels m) (q ⋄ block f ds) (u.lifted (b.scheme.root.eval ρ))

theorem Script.build (hw : 0 ∉ W) (proj : Projections W) (b : Script W) (z : Term → Bool) :
    ∃ ds : List F, WorksFor b z ds := by
  obtain ⟨ds,leaves⟩ := all_leaves hw proj z b.scheme.root.subs
  obtain ⟨es,equations⟩ := Term.offers W b.scheme.root b.good.1
  refine ⟨ds ++ es ++ b.rows,?_⟩
  intro m p q k u ρ f depth line h hf hs hq ct n ne
  have site := Term.sites b.good h depth line
  obtain ⟨gd,rd⟩ := leaves (fun _ hi => Term.checks_sub h hi) (fun i hi => (site i hi).1)
    hf hs hq ct n
  obtain ⟨ge,re⟩ := equations hf hs gd
  have guard := guards b.good rd (fun t ht => m.stream.member_left (ne t ht))
  rw [block_append,block_append,← assoc,← assoc,← print_star b.good (hs _ b.scheme.root.root_in)]
  apply b.works m _ f ge (fun i => (hf i).1) (fun i => (hf i).2)
  intro B hb
  obtain ⟨B,hb₁,rfl⟩ := List.mem_map.mp hb
  rcases List.mem_append.mp hb₁ with hb|hb
  · rcases Term.split _ hb with e|l
    · exact re B e
    obtain ⟨i,hi,hi'⟩ := Term.leaf_in l
    exact m.stream.member_left (rd i hi B hi')
  exact m.stream.member_left (guard B hb)

structure Program (b : Script W) where
  flag : Term → Bool
  rows : List F
  works : WorksFor b flag rows

omit [View] in
private theorem finite_flags (ts : List Term) :
    ∃ ls : List (Term → Bool), ∀ z : Term → Bool, ∃ f ∈ ls, ∀ i ∈ ts, f i = z i := by
  induction ts with
  | nil => exact ⟨[fun _ => false],fun _ => ⟨_,List.mem_singleton_self _,by simp⟩⟩
  | cons t ts ih =>
    obtain ⟨ls,h⟩ := ih
    let extend (f : Term → Bool) (z : Bool) := fun i => if i=t then z else f i
    refine ⟨ls.flatMap (fun f => [extend f false,extend f true]),?_⟩
    intro z
    obtain ⟨f,hf,g⟩ := h z
    refine ⟨extend f (z t),List.mem_flatMap.mpr ⟨f,hf,?_⟩,?_⟩
    · cases z t <;> simp
    intro i hi
    by_cases e : i=t
    · simp [extend,e]
    simp only [extend,if_neg e]
    exact g i ((List.mem_cons.mp hi).resolve_left e)

theorem Script.emit (hw : 0 ∉ W) (proj : Projections W) (b : Script W) :
    ∃ programs : List (Program b), ∀ z : Term → Bool, ∃ pr ∈ programs,
      ∀ i ∈ b.scheme.root.subs, pr.flag i = z i := by
  obtain ⟨ls,h⟩ := finite_flags b.scheme.root.subs
  let choose (z : Term → Bool) : Program b :=
    ⟨z,(b.build hw proj z).choose,(b.build hw proj z).choose_spec⟩
  refine ⟨ls.map choose,?_⟩
  intro z
  obtain ⟨f,hf,e⟩ := h z
  exact ⟨choose f,List.mem_map.mpr ⟨f,hf,rfl⟩,e⟩

end
end SIT.Sharp.Recast.Axiom

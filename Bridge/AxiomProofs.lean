import Bridge.AxiomReady
import Bridge.AxiomRequests
import Bridge.Answers
import Bridge.NodeLibrary
import Bridge.ReplayResult

/-! # Using the prefix facts to discharge schematic name premises -/
namespace SIT.Sharp.Recast.Axiom
variable [View]
open FragDef FragLengthGraph
open Names (wrappedWord Answers Answered)
noncomputable section
variable {m : World} {p a q r : m.R.Word} {W : List Nat} {d : Nat}
  {L : List (Script W)} {b : Script W} {ρ f : Env m}
  {u : Build.Data p d W} {z : Term → Bool}

def Records (u : Build.Data p d W) (L : List (Script W)) (q : m.R.Word) :=
  ∀ A, Mark.retained lengthF p d A →
    CertTape.More u (Answers u (jobs L) task) A q

theorem Records.certified (h : Records u L q) : Certified u q := by
  constructor
  · intro x y hx g
    rw [← u.term_eq g]
    exact (h x hx).1.1
  · intro x y hx g matrix
    rw [← u.term_eq g]
    exact (h x hx).1.2 matrix

theorem Records.extend (h : Records u L q) (e : Pref q r) : Records u L r :=
  fun A hA => ⟨CertTape.stable u e (h A hA).1,
    Names.Answers.stable e (h A hA).2⟩

theorem Records.premises (h : Records u L q) (hb : b ∈ L) (ha : m.stream.member p a)
    (g : Hits b.scheme a ρ) (w : Flags b.scheme z ρ) (k : Sound u b.scheme ρ f) :
    (∀ i ∈ b.scheme.root.subs, Named W z f q i) ∧
    (∀ t ∈ b.scheme.ne, Apart W f q t) := by
  have key (i) (hi : i ∈ b.scheme.root.subs) (e : i.flag=false) :
      (ρ i).isName ∧ u.name (ρ i) (wrappedWord W (f i)) := by
    have v := (k.2.2 i hi).1
    rw [Build.input,e,← g.2.2.2.2 _ hi] at v
    exact v
  have reply (i j) (hi : i ∈ b.scheme.root.subs) (hj : j ∈ b.scheme.root.subs)
      (ei : i.flag = false) (ej : j.flag = false) : Answered u (ρ i,ρ j) q :=
    (h _ (Mark.line_retained _ d ha)).2 (b,i,j) (job_iff.mpr ⟨hb,hi,hj⟩) _
      (.inl ⟨ρ,⟨g,(key _ hi ei).1,(key _ hj ej).1⟩,rfl⟩)
  constructor
  · intro i hi e
    rw [w i hi]
    exact (reply i i hi hi e e).left (key _ hi e).2
  · intro t ht
    obtain ⟨v,x⟩ := b.good.2.2.2.1 t ht
    exact (reply _ _ v x rfl rfl).apart (key _ v rfl).2 (key _ x rfl).2 (g.2.2.1 _ ht)

structure Collection (W : List Nat) where
  scripts : List (Script W)
  all : ∀ {m : World} {a : m.R.Word}, (Recast.labels m).ax a →
    (∃ B ∈ T0.axioms, a = m.R.word (Words.word B)) ∨
    ∃ b ∈ scripts, ∃ ρ : Env m, b.scheme.root.checks ρ ∧
      b.scheme.sep ρ ∧ b.scheme.root.eval ρ = a
  projections : Projections W

theorem collections : Node.Ready (fun W => Nonempty (Collection W)) := by
  obtain ⟨xs,x⟩ := scripts
  obtain ⟨ys,y⟩ := projections
  refine ⟨xs ++ ys,?_⟩
  intro W _ h
  obtain ⟨L,_,_,ok⟩ := x W (fun i hi => h i (List.mem_append_left _ hi))
  obtain ⟨proj⟩ := y W (fun i hi => h i (List.mem_append_right _ hi))
  exact ⟨⟨L,ok,proj⟩⟩

theorem library : ∃ W, 0 ∉ W ∧ Nonempty (Node.Library W) ∧
    Nonempty (Binary.Programs W) ∧ Nonempty (Collection W) :=
  (Node.Ready.both Node.library (Node.Ready.both Binary.ready collections)).choose
end
end SIT.Sharp.Recast.Axiom

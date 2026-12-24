import SIT.SharpNodeProjection

/-! # Literal programs supplying the three kinds of variable certificates -/
namespace SIT.Sharp.Node.Projection
open Form Semantics Words
open Syntax (printed Works block Good labels)
open Names (wrappedWord)
noncomputable section
variable {m : World} {W : List Nat} {z : Bool} {k : Field} {j : Nat} {x y q : m.R.Word}

structure Programs (W : List Nat) where
  introRows : Nat → List F
  denyRows : Nat → List F
  rows : Field → Bool → List F
  intro_ok : ∀ i, Works [] (introLiteral W i).embed (introRows i)
  deny_ok : ∀ i ∈ [1,2,3,4], Works [first W i,FragName.Templates.different W]
    (last W i) (denyRows i)
  ok : ∀ k ∈ requests, ∀ z, Works (inputs W k z) (output W k) (rows k z)

theorem ready : Ready (fun W => Nonempty (Programs W)) := by
  have h := Ready.list [1,2,3,4] (fun W i =>
      ∃ ds, Works [first W i,FragName.Templates.different W] (last W i) ds)
    (fun i _ => deny i)
  have u := Ready.list requests (fun W k =>
      (∃ ds, Works (inputs W k false) (output W k) ds) ∧
      (∃ ds, Works (inputs W k true) (output W k) ds))
    (fun k hk => Ready.both (lift hk false) (lift hk true))
  obtain ⟨xs,g⟩ := Ready.both h u
  refine ⟨xs,?_⟩
  intro W hw c
  obtain ⟨hs,us⟩ := g W hw c
  have a (i : Nat) := Names.fixed (introduce hw i)
  have b (i : Nat) : ∃ ds, i ∈ [1,2,3,4] →
      Works [first W i,FragName.Templates.different W] (last W i) ds := by
    by_cases hi : i ∈ [1,2,3,4]
    · obtain ⟨ds,e⟩ := hs i hi
      exact ⟨ds,fun _ => e⟩
    · exact ⟨[],fun h => (hi h).elim⟩
  have v (k : Field) (z : Bool) :
      ∃ ds, k ∈ requests → Works (inputs W k z) (output W k) ds := by
    by_cases hk : k ∈ requests
    · have ok : ∃ ds, Works (inputs W k z) (output W k) ds := by
        cases z
        · exact (us k hk).1
        · exact (us k hk).2
      obtain ⟨ds,e⟩ := ok
      exact ⟨ds,fun _ => e⟩
    · exact ⟨[],fun h => (hk h).elim⟩
  exact ⟨⟨fun i => Classical.choose (a i),fun i => Classical.choose (b i),
    fun k z => Classical.choose (v k z),fun i => Classical.choose_spec (a i),
    fun i => Classical.choose_spec (b i),fun k hk z => Classical.choose_spec (v k z) hk⟩⟩

theorem Programs.intro (P : Programs W) (i : Nat) (hq : Good q)
    (hf : (Syntax.exam m).form x) :
    m.stream.accept (labels m) (q ⋄ block (fun _ => x) (P.introRows i))
      (m.R.word (word (introLiteral W i))) := by
  have v := P.intro_ok i m q (fun _ => x) hq (fun _ => hf) (fun _ => hf.1.1.clean) (by simp)
  rw [printed,FragModal.Model.print_embed] at v
  exact v

theorem Programs.exclude (P : Programs W) (hj : j ∈ [1,2,3,4]) (hq : Good q)
    (hx : (Syntax.exam m).form x) (hy : (Syntax.exam m).form y)
    (ey : wrappedWord W y = m.R.word (word (ref W j)))
    (a : m.stream.member q (m.R.word (word (introLiteral W j))))
    (b : m.stream.member q (Names.separated (wrappedWord W x) (wrappedWord W y))) :
    m.stream.accept (labels m) (q ⋄ block (Names.args x y) (P.denyRows j))
      (denial j (wrappedWord W x)) := by
  have h (i : Bool) : (Syntax.exam m).form (Names.args x y i) := by
    cases i
    · exact hx
    · exact hy
  have v := P.deny_ok j hj m q (Names.args x y) hq h (fun i => (h i).1.1.clean)
  rw [print_last] at v
  apply v
  intro B hB
  rcases List.mem_cons.mp hB with rfl|u
  · rw [print_first _ _ _ ey]
    exact a
  · obtain rfl := List.mem_singleton.mp u
    rw [Names.print_different]
    exact b

theorem Programs.run (P : Programs W) (hk : k ∈ requests) (hq : Good q)
    (hx : (Syntax.exam m).form x)
    (a : m.stream.member q (Names.certificate z (wrappedWord W x)))
    (b : ∀ j ∈ forbidden k, m.stream.member q (denial j (wrappedWord W x))) :
    m.stream.accept (labels m) (q ⋄ block (fun _ => x) (P.rows k z))
      (k.line (wrappedWord W x)) := by
  have v := P.ok k hk z m q (fun _ => x) hq (fun _ => hx) (fun _ => hx.1.1.clean)
  rw [output,Field.print,Names.print_prev] at v
  apply v
  intro B hB
  rcases List.mem_cons.mp hB with rfl|u
  · rw [Names.print_certified]
    exact a
  · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp u
    rw [print_last]
    exact b j hj

end
end SIT.Sharp.Node.Projection

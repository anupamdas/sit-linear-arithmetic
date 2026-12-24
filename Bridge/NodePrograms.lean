import Bridge.NodePlain
import Bridge.NameRaw

/-! # Using the fixed local programs on literal table operands -/
namespace SIT.Sharp.Recast.Node.Plain
variable [View]
open Grammar Words Names Syntax
open QNames (headers)
noncomputable section
variable {m : World} {W : List Nat} {q : m.R.Word} {f : J → m.R.Word}
  {b : Bool} {d : Tok}

structure Programs (W : List Nat) where
  rows : Tok → Bool → List F
  correct : ∀ d b, allowed d b → Works (inputs W d b) (output W d b) (rows d b)

private theorem each (d : Tok) (b : Bool) :
    Ready (fun W => ∃ ds, allowed d b → Works (inputs W d b) (output W d b) ds) := by
  by_cases h : allowed d b
  · obtain ⟨xs,f⟩ := literal h
    refine ⟨xs,?_⟩
    intro W hw c
    obtain ⟨ds,g⟩ := f W hw c
    exact ⟨ds,fun _ => g⟩
  · exact ⟨[],fun _ _ _ => ⟨[],fun ok => (h ok).elim⟩⟩

theorem ready : Ready (fun W => Nonempty (Programs W)) := by
  obtain ⟨xs,h⟩ := Ready.list formTags (fun W d => ∀ b ∈ [false,true],
    ∃ ds, allowed d b → Works (inputs W d b) (output W d b) ds)
    (fun d _ => Ready.list _ _ (fun b _ => each d b))
  refine ⟨xs,?_⟩
  intro W hw c
  have f (d : Tok) (b : Bool) :
      ∃ ds, allowed d b → Works (inputs W d b) (output W d b) ds := by
    by_cases hd : d ∈ formTags
    · exact h W hw c d hd b (by cases b <;> simp)
    · exact ⟨[],fun k => (hd k.1).elim⟩
  exact ⟨⟨fun d b => Classical.choose (f d b),fun d b => Classical.choose_spec (f d b)⟩⟩

def operands (W : List Nat) (d : Tok) (a : J → m.R.Word) :=
  let p := fun j => m.R.word ((layout W).pre d j)
  match (slots d).length with
  | 1 => p 0 ⋄ a 0
  | 2 => p 1 ⋄ a 0 ⋄ p 0 ⋄ a 1
  | _ => p 2 ⋄ a 0 ⋄ p 1 ⋄ a 1 ⋄ p 0 ⋄ a 2

def assembled (W : List Nat) (d : Tok) (a : J → m.R.Word) :=
  m.R.word ((layout W).header d) ⋄ operands W d a

theorem print_raw (W : List Nat) (f : J → m.R.Word) (h : d ∈ formTags) :
    printed f (wrapped W (raw d)) = assembled W d (fun i => wrappedWord W (f i)) := by
  have e : (slots d).length = (FragScan.Grammar.slots d).length := by cases d <;> rfl
  have k : (slots d).length = 1 ∨ (slots d).length = 2 ∨ (slots d).length = 3 := by
    cases d <;> first | decide | simp [formTags] at h
  unfold assembled operands raw
  rcases k with k|k|k <;> rw [k]
  · exact print1 (m := m.target) hasWords W f d (e.symm.trans k) (0 : J)
  · exact print2 (m := m.target) hasWords W f d (e.symm.trans k) (0 : J) 1
  · exact print3 (m := m.target) hasWords W f d (e.symm.trans k) (0 : J) 1 2

omit [View] in
theorem print_prev (W : List Nat) (f : J → m.R.Word) (j : J) :
    printed f (prior W j) = wrappedWord W (f j) :=
  print_wrap (m := m.target) hasWords W f (.hole j 0)

theorem Programs.run (P : Programs W) (h : allowed d b) (hq : Good q)
    (hf : ∀ i, (exam m).form (f i))
    (facts : ∀ j, m.stream.member q ((need d b j).line (wrappedWord W (f j)))) :
    m.stream.accept (labels m) (q ⋄ block f (P.rows d b))
      ((request b).line (assembled W d (fun i => wrappedWord W (f i)))) := by
  have v := P.correct d b h m q f hq hf (fun i => (hf i).1.1.clean)
  rw [output,Field.print,print_raw _ _ h.1] at v
  apply v
  intro a ha
  simp only [inputs,List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl|rfl|rfl <;> rw [Field.print,print_prev] <;> exact facts _

end
end SIT.Sharp.Recast.Node.Plain

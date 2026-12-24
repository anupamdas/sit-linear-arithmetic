import Bridge.NodeInputs
import Bridge.NodePrograms
import Bridge.BindRun

/-!
# A simultaneous fixed library of description certificates at level zero

One vacuous prefix works for the name programs, the three name
projections, all formation and ordinary matrix rules, and all nine
recognised guards, MSP included. Every supplied extension is a fixed
list of formulas over literal operands, chosen before the model.
-/
namespace SIT.Sharp.Recast.Node
variable [View]
open Form Semantics Words Grammar
open Syntax (printed block)
noncomputable section
variable {W : List Nat} {m : World} {b : Bool} {q : m.R.Word}

def defaultFact (W : List Nat) (b : Bool) : Fm :=
  (Plain.request b).fact (layout W).fallback

omit [View] in
theorem defaultValid (m : World) (b : Bool) :
    (Plain.request b).valid m (m.R.word (word (Form.eq 0 0))) := by
  cases b
  · exact tallies.form_word _
  · change Syntax.matrix tallies FragLengthGraph.lengthF m _
    rw [Syntax.matrix_standard,← levelZero_admits]
    exact ⟨rfl,trivial,by decide⟩

theorem defaultProof (hw : 0 ∉ W) (b : Bool) : Source (defaultFact W b) := by
  have hd : Describes (layout W).fallback (word (Form.eq 0 0)) := desc_word hw _
  refine (equivalent (A := defaultFact W b) (Field.wf_fact _ hd.1)).mpr ?_
  intro m σ
  let U : Empty → m.D → Prop := fun i => nomatch i
  apply (Aux.sat_embed m.M U σ _).mp
  rw [embed_empty]
  exact Field.sat_fact (Plain.request b) σ (defaultValid m.J b)
    (fun τ => by rw [← embed_empty (layout W).fallback,Aux.sat_embed]; exact hd.2 m τ)

theorem defaultWord (W : List Nat) (b : Bool) (m : World) :
    m.R.word (word (defaultFact W b)) =
      (Plain.request b).line (m.R.word (word (layout W).fallback)) := by
  let f : Empty → m.R.Word := fun j => nomatch j
  refine (FragModal.Model.print_embed (m := m.target) hasWords f (defaultFact W b)).symm.trans ?_
  rw [embed_empty,defaultFact]
  exact (Field.print _ f _).trans (congrArg (Field.line _)
    (by rw [printed,← embed_empty (layout W).fallback,FragModal.Model.print_embed,embed_empty]; rfl))

structure Library (W : List Nat) where
  fresh : 0 ∉ W
  names : Names.Programs W
  projection : Projection.Programs W
  plain : Plain.Programs W
  defaultRows : Bool → List (Form Bool)
  default_ok : ∀ b, Works [] (defaultFact W b).embed (defaultRows b)
  guardRows : Bind.Tree → List Bind.F
  guard_ok : ∀ t ∈ Bind.patterns, Bind.extension W t (guardRows t)

theorem Library.defaultRun (L : Library W) (b : Bool) (hq : Good q)
    {x : m.R.Word} (hx : tallies.form m x) :
    m.stream.accept (labels m) (q ⋄ block (fun _ => x) (L.defaultRows b))
      ((Plain.request b).line (m.R.word (word (layout W).fallback))) := by
  have v := L.default_ok b m q (fun _ => x) hq (fun _ => hx) (fun _ => hx.1.1.clean) (by simp)
  rw [printed,FragModal.Model.print_embed] at v
  rw [← defaultWord]
  exact v

theorem library : Ready (fun W => Nonempty (Library W)) := by
  obtain ⟨xs,h⟩ := Ready.both Names.ready
    (Ready.both Projection.ready (Ready.both Plain.ready Bind.ready))
  refine ⟨xs,?_⟩
  intro W hw cover
  obtain ⟨⟨a⟩,⟨b⟩,⟨c⟩,⟨d⟩⟩ := h W hw cover
  have fallback (b : Bool) := closedScript (P := Bool) (defaultProof hw b)
  have guard (t : Bind.Tree) : ∃ ds, t ∈ Bind.patterns → Bind.extension W t ds := by
    by_cases ht : t ∈ Bind.patterns
    · obtain ⟨ds,f⟩ := Bind.run d hw ht
      exact ⟨ds,fun _ => f⟩
    · exact ⟨[],fun h => (ht h).elim⟩
  exact ⟨⟨hw,a,b,c,fun j => Classical.choose (fallback j),
    fun j => Classical.choose_spec (fallback j),fun t => Classical.choose (guard t),
    fun t => Classical.choose_spec (guard t)⟩⟩

omit [View] in
theorem Ready.choose {Q : List Nat → Prop} (h : Ready Q) : ∃ W, 0 ∉ W ∧ Q W := by
  obtain ⟨xs,g⟩ := h
  let W := xs.filter (· != 0)
  have hw : 0 ∉ W := by simp [W]
  exact ⟨W,hw,g W hw (fun j hj ne => by simp [W,hj,ne])⟩

theorem library_exists : ∃ W, Nonempty (Library W) := by
  obtain ⟨W,_,g⟩ := library.choose
  exact ⟨W,g⟩

end
end SIT.Sharp.Recast.Node

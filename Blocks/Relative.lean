import Blocks.Presentation

/-!
# A second modality for use only inside the upper bound

The external checker t stays unchanged. The auxiliary test is a literal
relativization in the same syntax so that the existing fixed-point
construction applies to it directly.
-/
namespace Blocks.Cut
open SIT SIT.Semantics SIT.FragBuss SIT.FragPresentation SIT.FragLengthGraph SIT.Form
open SIT.FragModal (TestAt sat_test sat_box)

def jtest (t : Graph.Test) : Graph.Test where
  check := conj (member 3) (rel t.check)
  wf := ⟨member_wf 3,rel_wf _ t.wf⟩
  fresh i u v := ⟨member_fresh v,rel_fresh _ (t.fresh i u v)⟩

abbrev JBox (t : Graph.Test) := B (jtest t)

variable {D : Type} {R : Ops D} {f : Formula} {t : Graph.Test}
  (b : R.Basic) (h : PInduction R) (hl : Means R lengthF)

def sub : World := ⟨_,(inner b h).ops,(inner b h).basic b,inner_length b h⟩

include b h hl

theorem jcheck (t : Graph.Test) (x : D) (y : (inner b h).El) :
    TestAt (jtest t) R.graphs x y.val ↔
      ∃ hx : (inner b h).mem x, TestAt t (sub b h).M ⟨x,hx⟩ y := by
  let σ : Val D := fun i => if i = 3 then x else y.val
  have aux : TestAt (jtest t) R.graphs x y.val ↔
      (inner b h).mem x ∧ R.graphs.sat σ (rel t.check) := by
    have test := (sat_test (jtest t) R.graphs σ).symm
    rw [show (jtest t).check =
      conj (member 3) (rel t.check) from rfl,Str.sat_conj,member_iff b h hl] at test
    exact test
  have same (hx : (inner b h).mem x) : R.graphs.sat σ (rel t.check) ↔
      TestAt t (sub b h).M ⟨x,hx⟩ y := by
    let τ : Val (inner b h).El := fun i => if i = 3 then ⟨x,hx⟩ else y
    have e : (inner b h).lift τ = σ := by
      funext i; by_cases u : i = 3 <;> simp [Domain.lift,τ,σ,u]
    rw [← e,rel_sat b h hl _ t.wf]
    exact sat_test t _ τ
  rw [aux]
  exact ⟨fun ⟨hx,g⟩ => ⟨hx,(same hx).mp g⟩,fun ⟨hx,g⟩ => ⟨hx,(same hx).mpr g⟩⟩

theorem jbox_iff (t : Graph.Test) (a : Fm) (σ : Val D) (τ : Val (inner b h).El) :
    R.graphs.sat σ (JBox t a) ↔ (sub b h).M.sat τ (B t a) := by
  rw [sat_box (Ground.canon b) (jtest t) a,sat_box (sub b h).std t a]
  unfold FragModal.HasProof FragModal.Certified
  rw [← Ground.coe (Ground.canon b) (inner b h) (sub b h).std]
  constructor
  · rintro ⟨x,u⟩
    obtain ⟨hx,v⟩ := (jcheck b h hl _ _ _).mp u
    exact ⟨_,v⟩
  · rintro ⟨x,u⟩
    exact ⟨x.val,(jcheck b h hl _ _ _).mpr ⟨x.2,u⟩⟩

theorem upwards (reads : Reads f t.check) (hb : f.bounded = true) (a : Fm) (σ : Val D) :
    R.graphs.sat σ (JBox t a) → R.graphs.sat σ (B t a) := by
  let m : World := ⟨D,R,b,hl⟩
  let τ : Val (inner b h).El := fun _ => (inner b h).ops.zero
  rw [jbox_iff b h hl _ _ σ τ,reads.box (sub b h),reads.box m]
  rintro ⟨p,hp⟩
  have e := (absolute b h hb _).mp hp
  have g : (inner b h).lift (pair p ((sub b h).std.emb (Words.code a))) =
      pair p.val (m.std.emb (Words.code a)) := by
    rw [← Ground.coe m.std (inner b h) (sub b h).std]
    exact pair_map (fun u : (inner b h).El => u.val) p _
  rw [g] at e
  exact ⟨_,e⟩

omit b h hl in
theorem JBox_out (reads : Reads f t.check) (hb : f.bounded = true) (a : Fm) :
    Proves S (imp (JBox t a) (B t a)) := by
  refine Blocks.complete (a := imp (JBox t a) (B t a)) ⟨B_wf _ _,B_wf _ _⟩ ?_
  intro D _ M hm
  obtain ⟨R,rfl,b,l,h⟩ := expansion.mp hm
  exact upwards b h l reads hb a

end Blocks.Cut


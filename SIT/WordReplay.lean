import SIT.ReplayStep

/-!
# Internal replay of an ordinary substitution-free proof

The induction is over scales of arbitrary input prefixes, using the
single bounded formula for Stage. There is no induction over a Lean
list of proof lines. One source line pays for one lift and at most
one attachment. The last line is replayed without an attachment, and
the final MP produces the target as the actual last line.
-/

namespace SIT.WordReplay
open Semantics RingOps Scan UniformB
open Param (Model Ctx WFun Fun Family)
variable {m : Model} {L : Lines.Labels m.R.Word} {f : m.R.Word → m.R.Word}
    {p r s q a b : m.R.Word} {C : Nat} {n : m.D}

theorem empty_state (f : m.R.Word → m.R.Word) (C : Nat) (p : m.R.Word)
    (hs : Good L s) : State L f C p s (m.R.stream m.ind).empty s := by
  let S := m.R.stream m.ind
  have notMem (a) : ¬ S.member S.empty a := by
    rintro ⟨_,h⟩
    exact S.no_segment_empty h
  refine ⟨Pref.refl _,hs,⟨fun a ha => (notMem a ha).elim,
    fun _ _ _ _ ha => (notMem _ ha).elim⟩,?_⟩
  change m.M.le s.scale (m.R.mulFn s.scale (power m (m.R.emb 1) C))
  rw [power_one,m.R.mul_one]
  exact m.R.refl _

theorem stage_step (h : Templates L f C p s)
    (hp : Good L p) (hs : Good L s) (budget : m.M.le (limit (C+C) s p) n)
    (w : m.R.Word)
    (ih : ∀ v : m.R.Word, m.R.LT v.scale w.scale → Stage L f (C+C) p s n v) :
    Stage L f (C+C) p s n w := by
  intro hw hb
  have le := m.R.trans (m.R.mul_le_mul_left s.scale (power_mono hw.le (C+C))) budget
  refine ⟨le,?_⟩
  suffices ∃ q, State L f (C+C) p s w q by
    obtain ⟨q,hq⟩ := this
    exact ⟨q,m.R.trans hq.2.2.2 le,hq⟩
  rcases last_line hb with rfl | ⟨r,a,hr,ha,rfl⟩
  · exact ⟨s,empty_state f _ p hs⟩
  · obtain ⟨q,_,hq⟩ := (ih r (push_lt r a) (trans (push_pref r a) hw) hr).2
    exact extend h hp hr ha hw hq

section
variable {Γ : Ctx} {src seed : WFun Γ} {bound : Fun Γ} {labels : Family}
    {lifted : Transform Γ} {σ : Val m.D} {x : Γ.X m}

/-- One bounded induction, with an arbitrary common context for
the labels, the table-dependent lift and the numerical bound. -/
theorem replay (h : Within Γ labels bound) (hf : LiftDef Γ lifted)
    (hp : WNum Γ src) (hs : WNum Γ seed) (hn : Num Γ bound)
    (h0 : 0 ∉ Γ.names) (hx : Γ.sat m σ x)
    (library : Templates (labels m) (lifted m x) C (src m x) (seed m x))
    (source : Good (labels m) (src m x)) (initial : Good (labels m) (seed m x))
    (budget : m.M.le (limit (C+C) (seed m x) (src m x)) (bound m x))
    {w : m.R.Word} (hw : Pref w (src m x)) (hb : (m.R.stream m.ind).breakAt w) :
    ∃ q, State (labels m) (lifted m x) (C+C) (src m x) (seed m x) w q := by
  have ind := wordInductionCtx h.k hp.scale h0
    (P := fun m x => Stage (labels m) (lifted m x) (C+C) (src m x) (seed m x) (bound m x))
    (by
      intro Δ ρ e v hv
      have g : LiftDef Δ (fun m y => lifted m (ρ m y)) := by
        intro Θ τ j a ha
        exact hf (e.comp j) ha
      exact stage_def (h.lift e) g (hp.lift e) (hs.lift e) (hn.lift e) _ hv)
    m σ x hx (fun v _ => stage_step library source initial budget v)
  obtain ⟨q,_,hq⟩ := (ind w hw.le hw hb).2
  exact ⟨q,hq⟩

/-- Uncached terminal replay. All prior implications have been
processed in the induction, so MP is still one line. -/
theorem terminal (h : Within Γ labels bound) (hf : LiftDef Γ lifted)
    (hp : WNum Γ src) (hs : WNum Γ seed) (hn : Num Γ bound)
    (h0 : 0 ∉ Γ.names) (hx : Γ.sat m σ x)
    (library : Templates (labels m) (lifted m x) C (src m x) (seed m x))
    (source : (m.R.stream m.ind).accept (labels m) (src m x) a)
    (initial : Good (labels m) (seed m x))
    (budget : m.M.le (limit (C+C) (seed m x) (src m x)) (bound m x)) :
    let S := m.R.stream m.ind
    ∃ u, Good (labels m) u ∧ S.member u (lifted m x a) ∧
      m.M.le u.scale (limit (C+C) (seed m x) (src m x)) := by
  let S := m.R.stream m.ind
  have hm := S.accept_member _ source
  obtain ⟨r,hr,he⟩ := source.2.2
  change src m x = S.push r a at he
  have ep : Pref r (src m x) := by rw [he]; exact push_pref _ _
  obtain ⟨q,hq⟩ := replay h hf hp hs hn h0 hx library source.1 initial budget ep hr
  have seg : S.segment (src m x) r a := he.symm ▸ S.push_seg hr source.2.1
  obtain ⟨u,_,gu,mu,bu⟩ := emit library hm ep (source.1.2 _ _ seg) hq
  refine ⟨u,gu,mu,?_⟩
  rw [he]
  exact pay hq.2.2.2 bu (growth_ge C u a)

end

/-- Append a fixed proof of the terminal implication and then a
literal final MP. Both complete words and all separators are charged. -/
theorem finish {w u B : m.R.Word}
    (hu : Good L u) (ha : (m.R.stream m.ind).member u a)
    (hw : (m.R.stream m.ind).accept L w (arrow L a B)) (form : L.form B)
    (clean : (m.R.stream m.ind).clean B) :
    let S := m.R.stream m.ind
    S.accept L (S.push (S.cat u w) B) B ∧
      (S.push (S.cat u w) B).scale = m.R.mulFn u.scale
        (m.R.mulFn w.scale (ModelMark.weight m B)) := by
  let S := m.R.stream m.ind
  have both := S.good_cat (S.ok_mono L) hu hw.1
  exact ⟨S.accept_snoc L both clean ⟨form,Or.inr (Or.inl
    ⟨a,S.member_left ha,S.member_right hu.1 (S.accept_member L hw)⟩)⟩,
    (push_scale _ _).trans (m.R.mul_assoc _ _ _)⟩

end SIT.WordReplay

import Bridge.ReplayStep

/-!
# Chronological verification on a fixed ordinary output tape

The bounded induction formula has two cut positions for the output
prefix. It includes the concrete checker, all lifted lines, and every
cached major implication needed by MP. A fixed final implication proof
can then be appended, ending the proof with precisely its conclusion.
-/
namespace SIT.Sharp.Recast.Chronological
open FragDef Semantics Grammar
variable {m : World} {Γ : Ctx m.D} {x : Γ.X} {σ : Val m.D}
    {p out : WFn m.h Γ} {f : Γ.X → Map m}
    {atCut : Γ.X → m.R.Word → m.R.Word → Prop}
    {mid : m.R.Word → m.R.Word → m.R.Word → Prop}

/-- The bookkeeping relation between an input boundary and the
corresponding output boundary is shared by all the induction steps. -/
def Located (m : World) (Γ : Ctx m.D) (loc : Γ.X → m.R.Word → m.R.Word → Prop) : Prop :=
  ∀ {Δ : Ctx m.D} {r : Δ.X → Γ.X}, Ext Δ Γ r → ∀ {u v : WFn m.h Δ},
    Counted m Δ u → Counted m Δ v → Pred m.O Δ (fun y => loc (r y) (u y) (v y))

theorem verify (hx : Γ.sat σ x) (hp : Counted m Γ p) (ho : Counted m Γ out)
    (hf : Reads m Γ p f) (loc : Located m Γ atCut)
    (input : ValidPrefix (p x)) (blocks : Blocks (p x) (out x) (f x) (atCut x) mid)
    (start : Checkpoint (out x) (atCut x m.stream.empty)) :
    Checkpoint (out x) (fun q => atCut x (p x) q ∧ Covers (f x) (p x) (p x) q) := by
  refine coupled_induct hx hp ho
    (P := fun y u v => atCut y u v ∧ Covers (f y) (p y) u v) ?_ ?_ ?_ _ (.refl _) input.1
  · intro Δ r e u v hu hv
    exact (loc e hu hv).and
      (Reads.covers (hf.lift e) (hp.lift e) hu.toWordDef hv.toWordDef)
  · obtain ⟨s,pref,good,k⟩ := start
    exact ⟨s,pref,good,k,covers_empty ..⟩
  · rintro u a v seg _ good ⟨k,c⟩
    exact blocks.step input seg good k c

theorem finish {q t a b : m.R.Word} (hq : ValidPrefix q) (ha : m.stream.member q a)
    (hb : tallies.form m b) (tail : m.stream.accept (L m) t (arrow a b)) :
    m.stream.accept (L m) (m.stream.push (q ⋄ t) b) b := by
  have both := m.stream.good_cat (m.stream.ok_mono (L m)) hq tail.1
  exact m.stream.accept_snoc _ both hb.1.1.clean
    ⟨hb,.inr (.inl ⟨a,m.stream.member_left ha,
      m.stream.member_right hq.1 (m.stream.accept_member _ tail)⟩)⟩

theorem replay {a b t : m.R.Word} (hx : Γ.sat σ x) (hp : Counted m Γ p) (ho : Counted m Γ out)
    (hf : Reads m Γ p f) (loc : Located m Γ atCut)
    (input : m.stream.accept (L m) (p x) a)
    (blocks : Blocks (p x) (out x) (f x) (atCut x) mid)
    (start : Checkpoint (out x) (atCut x m.stream.empty))
    (hb : tallies.form m b) (tail : m.stream.accept (L m) t (arrow (f x a) b)) :
    ∃ q, Pref q (out x) ∧ m.stream.accept (L m) (m.stream.push (q ⋄ t) b) b := by
  obtain ⟨q,pref,good,_,cover⟩ := verify hx hp ho hf loc input.1 blocks start
  have ha := m.stream.accept_member _ input
  exact ⟨q,pref,finish good (cover.1 _ ha ha) hb tail⟩

theorem replay_bound {q out t a : m.R.Word} (pref : Pref q out) :
    m.O.le (m.h.size (m.stream.push (q ⋄ t) a))
      (m.O.succ (m.O.add (m.O.add (m.h.size out) (m.h.size t)) (m.h.size a))) := by
  change m.O.le (m.h.size (((q ⋄ t) ⋄ a) ⋄ m.R.word [.sep])) _
  rw [size_cat,size_cat,size_cat,size_token,m.h.add_eq,m.h.add_eq,m.h.add_eq,m.h.emb_one]
  apply (m.h.discrete.add_le _ _ m.O.one).mp
  apply (m.h.discrete.add_le ..).mp
  apply (m.h.discrete.add_le ..).mp
  exact (size_le ..).mpr pref.le

end SIT.Sharp.Recast.Chronological

import SIT.FragNodeDef
import SIT.FragTypedChild

/-! # Existence and scale bound for a row of the description table -/
namespace SIT.FragNode.Layout
open Semantics.RingOps FragScan Words
open FragScan.Grammar (tallies slots formTags Args)
open FragTable (Model power power_one power_add power_mono power_mul_dist)

def NameBound (m : Model) (N : m.R.Word → m.R.Word → Prop) (C : Nat) :=
  ∀ a : m.R.Word, a.isName → ∃ z, N a z ∧ m.stream.clean z ∧
    m.M.le z.scale (power m a.scale C)

def Ready (L : Layout) {m : Model} (C : Nat) (r a : m.R.Word) :=
  tallies.form m a ∧ ∃ z, m.stream.lookup r a z ∧
    m.M.le z.scale (power m a.scale (L.cost C))

variable {m : Model} {N : m.R.Word → m.R.Word → Prop} {L : Layout} {n : m.D}
  {d : Tok} {r a x : m.R.Word} {bs : List Bool} {C : Nat}

private theorem power_emb (m : Model) (x k : Nat) :
    power m (m.R.emb x) k = m.R.emb (x^k) := FragModal.power_emb m.R x k

private theorem power_le_power (x : m.R.Word) {i j : Nat} (h : i ≤ j) :
    m.M.le (power m x.scale i) (power m x.scale j) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [power_add]
  have le := m.R.mul_le_mul_left (power m x.scale i)
    (FragTable.power_ge_one (FragTable.word_one x) k)
  rwa [m.R.mul_one] at le

theorem pieces (L : Layout) (hN : NameBound m N C) (d : Tok)
    (h : Args (L.Ready C r) bs x) :
    ∃ y, L.parts N r d bs x y ∧ m.stream.clean y ∧
      m.M.le y.scale (m.R.mulFn (power m (m.R.emb 16) (L.overhead d bs))
        (power m x.scale (L.cost C))) := by
  let S := m.stream
  induction bs generalizing x with
  | nil =>
    cases (show x = _ from h)
    refine ⟨S.empty,⟨rfl,rfl⟩,S.clean_empty,?_⟩
    change m.M.le (m.R.emb 1) (m.R.mulFn (m.R.emb 1) (power m (m.R.emb 1) (L.cost C)))
    rw [power_one,m.R.one_mul]
    exact m.R.refl _
  | cons j bs ih =>
    obtain ⟨a,u,rfl,ha,hu⟩ := h
    obtain ⟨v,hv,hc,hl⟩ := ih hu
    have part : ∃ z, input N r j a z ∧ S.clean z ∧
        m.M.le z.scale (power m a.scale (L.cost C)) := by
      cases j
      · obtain ⟨z,hz,hc,hl⟩ := hN a ha
        refine ⟨z,hz,hc,m.R.trans hl (power_le_power a ?_)⟩
        exact Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _)
      · obtain ⟨hf,z,hz,le⟩ := ha
        obtain ⟨w,hw⟩ := hz
        exact ⟨z,⟨hf,w,hw⟩,hw.2.2.1.1,le⟩
    obtain ⟨z,hz,clean,le⟩ := part
    refine ⟨_,⟨a,u,rfl,z,v,rfl,hz,hv⟩,
      S.clean_cat (L.preClean m d _) (S.clean_cat clean hc),?_⟩
    rw [scaleJoin,scaleJoin,scaleJoin,overhead,power_add,power_mul_dist,
      m.R.word_scale,Header.scale,← power_emb,m.R.mul_assoc]
    apply m.R.mul_le_mul_left
    rw [← m.R.mul_assoc,m.R.mul_comm _ (power m a.scale _),m.R.mul_assoc]
    exact m.R.mul_le_mul le hl

theorem build_node (hN : NameBound m N C) (hd : d ∈ formTags) (h : Args (L.Ready C r) (slots d) x) :
    ∃ z, L.node N r (m.R.word [d] ⋄ x) z ∧ m.stream.entry z ∧
      m.M.le z.scale (power m (m.R.word [d] ⋄ x).scale (L.cost C)) := by
  obtain ⟨v,hv,hc,le⟩ := L.pieces hN d h
  refine ⟨_,⟨d,hd,x,v,rfl,rfl,hv⟩,
    ⟨m.stream.clean_cat (L.clean m d) hc,
      fun e => L.live m d (m.stream.unit e).1⟩,?_⟩
  rw [scaleJoin,scaleJoin,power_mul_dist]
  apply m.R.trans (m.R.mul_le_mul_left _ le)
  rw [← m.R.mul_assoc,m.R.word_scale,Header.scale,← power_emb,← power_add]
  exact m.R.mul_le_mul_right _ (power_le_power (m.R.word [d]) (L.width_le C hd))

theorem build_default (L : Layout) (C : Nat) (h : tallies.form m a) :
    m.stream.entry (m.R.word (Words.word L.fallback)) ∧
    m.M.le (m.R.word (Words.word L.fallback)).scale (power m a.scale (L.cost C)) := by
  have ht := (tallies.form_word (m := m) L.fallback).1.1
  refine ⟨⟨ht.clean,ht.ne⟩,?_⟩
  rw [m.R.word_scale,Header.scale,Words.word_length,← power_emb]
  exact m.R.trans (power_mono (m.R.radix_least a.radix (mt (Word.eq_empty _).mpr h.1.1.ne)) _)
    (power_le_power a (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)))

theorem ready_args (h : Args (tallies.form m) (slots d) x)
    (access : ∀ i a, tallies.grammar.tree.child m n i (m.R.word [d] ⋄ x) a →
      L.Ready C r a) : Args (L.Ready C r) (slots d) x := by
  cases d
  case imp | iff =>
    obtain ⟨u,_,rfl,hu,v,_,rfl,hv,he⟩ := h
    cases (show _ = m.stream.empty from he)
    rw [rightId] at access ⊢
    refine Args.pair (i := true) (j := true) (access false u ?_) (access true v ?_)
    all_goals first | exact FragTable.Grammar.imp_child hu hv _ | exact FragTable.Grammar.iff_child hu hv _
  case neg =>
    obtain ⟨u,_,rfl,hu,he⟩ := h
    cases (show _ = m.stream.empty from he)
    rw [rightId] at access ⊢
    exact Args.single (i := true) (access false u
      (FragTable.Grammar.neg_child hu))
  case all =>
    obtain ⟨v,_,rfl,hv,u,_,rfl,hu,he⟩ := h
    cases (show _ = m.stream.empty from he)
    rw [rightId] at access ⊢
    exact Args.pair (i := false) (j := true) hv (access false u
      (FragTable.Grammar.all_child hv hu))
  case bd =>
    obtain ⟨v,_,rfl,hv,w,_,rfl,hw,u,_,rfl,hu,he⟩ := h
    cases (show _ = m.stream.empty from he)
    rw [rightId] at access ⊢
    exact Args.triple (i := false) (j := false) (k := true) hv hw (access false u
      (FragTable.Grammar.bd_child hv hw
        hu))
  all_goals simpa only [slots,Args,Bool.false_eq_true,if_false] using h

theorem build (L : Layout) (hN : NameBound m N C) (n : m.D) (hf : tallies.form m a)
    (access : ∀ i b, tallies.grammar.tree.child m n i a b → L.Ready C r b) :
    ∃ z, L.node N r a z ∧ m.stream.entry z ∧
      m.M.le z.scale (power m a.scale (L.cost C)) := by
  obtain ⟨d,hd,x,rfl,hx⟩ := hf.out
  exact build_node hN hd (ready_args hx access)

end SIT.FragNode.Layout

import SIT.BodyPass
import SIT.TypedIntro

/-! # Growth and totality of the first-pass word transducer -/
namespace SIT.BodyPass.Layout
open Semantics.RingOps Scan Words
open Scan.Grammar (Tallies slots formTags Args)
open Param (Model)
variable {m : Model} {T : Tallies} {L : Layout} {n : m.D} {d : Tok} {b : Bool}
  {p r a x y z : m.R.Word} {bs : List Bool} {k : Nat}

def Ready (L : Layout) (T : Tallies) (n : m.D) (r a : m.R.Word) :=
  T.markGrammar.form m n a ∧ ∃ z, (m.R.stream m.ind).lookup r a z ∧
    m.M.le z.scale (power m a.scale L.cost)

theorem pieces (L : Layout) (T : Tallies) (d : Tok)
    (h : Args (L.Ready T n r) bs x)
    (lim : m.M.le (NameTrace.limit (NameDescriptions.fragments L.vars) x) n) :
    ∃ y, L.parts T m n r d bs x y ∧ (m.R.stream m.ind).clean y ∧
      m.M.le y.scale (m.R.mulFn (power m (m.R.emb 16) (L.overhead d bs))
        (power m x.scale L.cost)) := by
  let S := m.R.stream m.ind
  induction bs generalizing x with
  | nil =>
    cases (show x = _ from h)
    refine ⟨S.empty,⟨rfl,rfl⟩,S.clean_empty,?_⟩
    change m.M.le (m.R.emb 1) (m.R.mulFn (m.R.emb 1) (power m (m.R.emb 1) L.cost))
    rw [power_one,m.R.one_mul]
    exact m.R.refl _
  | cons j bs ih =>
    obtain ⟨a,u,rfl,ha,hu⟩ := h
    obtain ⟨v,hv,hc,hl⟩ := ih hu
      (m.R.trans (NameTrace.limit_mono _ (Word.right_le_cat_scale m.ind a u)) lim)
    have part : ∃ z, L.input T m n r j a z ∧ S.clean z ∧
        m.M.le z.scale (power m a.scale L.cost) := by
      cases j
      · have hn := m.R.trans (NameTrace.limit_mono _ (Word.left_le_cat_scale m.ind a u)) lim
        obtain ⟨z,hz⟩ := NameDescriptions.Describes.total L.vars ha
        refine ⟨z,hz.mono hn,hz.out.2.1,m.R.trans hz.out.2.2 (power_le_power a ?_)⟩
        exact Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _)
      · obtain ⟨hf,z,hz,le⟩ := ha
        obtain ⟨w,hw⟩ := hz
        exact ⟨z,⟨hf,w,hw⟩,hw.2.2.1.1,le⟩
    obtain ⟨z,hz,clean,le⟩ := part
    refine ⟨_,⟨a,u,rfl,z,v,rfl,hz,hv⟩,
      S.clean_cat (L.preClean m d _) (S.clean_cat clean hc),?_⟩
    rw [scaleJoin,scaleJoin,scaleJoin,overhead,Scan.power_add,ModelMark.power_mul_dist,
      m.R.word_scale,Header.scale,← power_emb,m.R.mul_assoc]
    apply m.R.mul_le_mul_left
    rw [← m.R.mul_assoc,m.R.mul_comm _ (power m a.scale _),m.R.mul_assoc]
    exact m.R.mul_le_mul le hl

theorem build_node (hd : d ∈ formTags) (h : Args (L.Ready T n r) (slots d) x)
    (lim : m.M.le (NameTrace.limit (NameDescriptions.fragments L.vars) x) n) :
    ∃ z, L.node T m n r (m.R.word [d] ⋄ x) z ∧ (m.R.stream m.ind).entry z ∧
      m.M.le z.scale (power m (m.R.word [d] ⋄ x).scale L.cost) := by
  obtain ⟨v,hv,hc,le⟩ := L.pieces T d h lim
  refine ⟨_,⟨d,hd,x,v,rfl,rfl,hv⟩,
    ⟨(m.R.stream m.ind).clean_cat (L.clean m d) hc,
      fun e => L.live m d ((m.R.stream m.ind).unit e).1⟩,?_⟩
  rw [scaleJoin,scaleJoin,ModelMark.power_mul_dist]
  apply m.R.trans (m.R.mul_le_mul_left _ le)
  rw [← m.R.mul_assoc,m.R.word_scale,Header.scale,← power_emb,← Scan.power_add]
  exact m.R.mul_le_mul_right _ (power_le_power (m.R.word [d]) (L.width_le hd))

theorem build_default (L : Layout) (T : Tallies) (h : T.form m a) :
    (m.R.stream m.ind).entry (m.R.word (Words.word L.fallback)) ∧
    m.M.le (m.R.word (Words.word L.fallback)).scale (power m a.scale L.cost) := by
  have ht := (T.form_word (m := m) L.fallback).1.1
  refine ⟨⟨ht.clean,ht.ne⟩,?_⟩
  rw [m.R.word_scale,Header.scale,Words.word_length,← power_emb]
  exact m.R.trans (power_mono (m.R.radix_least a.radix (mt (Word.eq_empty _).mpr h.1.1.ne)) _)
    (power_le_power a (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)))

theorem ready_args (h : Args (T.form m) (slots d) x)
    (bound : m.M.le (cap (m.R.word [d] ⋄ x)) n)
    (access : ∀ i a, T.markGrammar.tree.child m n i (m.R.word [d] ⋄ x) a →
      L.Ready T n r a) : Args (L.Ready T n r) (slots d) x := by
  have cast (u) (hu : Inside u x) (hf : T.form m u) : T.markGrammar.form m n u :=
    ⟨m.R.trans (cap_mono (hu.trans (Inside.right _ _)).le) bound,hf⟩
  cases d
  case imp | iff =>
    obtain ⟨u,_,rfl,hu,v,_,rfl,hv,he⟩ := h
    cases (show _ = (m.R.stream m.ind).empty from he)
    rw [rightId] at access cast ⊢
    have u' := cast u (Inside.left _ _) hu
    have v' := cast v (Inside.right _ _) hv
    refine Args.pair (i := true) (j := true) (access false u ?_) (access true v ?_)
    all_goals first | exact ModelMark.Grammar.imp_child u' v' _ | exact ModelMark.Grammar.iff_child u' v' _
  case neg =>
    obtain ⟨u,_,rfl,hu,he⟩ := h
    cases (show _ = (m.R.stream m.ind).empty from he)
    rw [rightId] at access cast ⊢
    exact Args.single (i := true) (access false u
      (ModelMark.Grammar.neg_child (cast u (Inside.refl _) hu)))
  case all =>
    obtain ⟨v,_,rfl,hv,u,_,rfl,hu,he⟩ := h
    cases (show _ = (m.R.stream m.ind).empty from he)
    rw [rightId] at access cast ⊢
    exact Args.pair (i := false) (j := true) hv (access false u
      (ModelMark.Grammar.all_child hv (cast u (Inside.right _ _) hu)))
  case bd =>
    obtain ⟨v,_,rfl,hv,w,_,rfl,hw,u,_,rfl,hu,he⟩ := h
    cases (show _ = (m.R.stream m.ind).empty from he)
    rw [rightId] at access cast ⊢
    exact Args.triple (i := false) (j := false) (k := true) hv hw (access false u
      (ModelMark.Grammar.bd_child hv hw
        (cast u ((Inside.right w u).trans (Inside.right _ _)) hu)))
  all_goals simpa only [slots,Args,Bool.false_eq_true,if_false] using h

theorem marked_form (source : ∀ a, (m.R.stream m.ind).member p a → T.form m a)
    (h : T.markGrammar.tree.marked m n p k a) : T.form m a := by
  obtain ⟨s,hs,r,u,hr,hu⟩ := h
  have aux : T.form m u := source u ⟨r,hr⟩
  clear hr hs
  induction s generalizing u with
  | nil =>
    cases (show u = a from hu)
    exact aux
  | cons i s ih =>
    obtain ⟨v,hv,h⟩ := hu
    exact ih v h (ModelMark.Grammar.child_form hv).2

theorem local_step (L : Layout) (T : Tallies) (k : Nat)
    (source : ∀ a, (m.R.stream m.ind).member p a → T.form m a)
    (parse : m.M.le (cap p) n)
    (names : m.M.le (NameTrace.limit (NameDescriptions.fragments L.vars) p) n)
    (size : m.M.le (power m p.scale L.cost) n) :
    ModelTable.LocalStep T.markGrammar.tree k L.cost (L.spec T k) m n p := by
  intro a r q h state ready
  have ha := marked_form source h
  have le := ModelMark.Tree.marked_bound h
  have built : ∃ z, L.rule T m n r k p a z ∧ (m.R.stream m.ind).entry z ∧
      m.M.le z.scale (power m a.scale L.cost) := by
    by_cases marked : T.markGrammar.tree.marked m n p k a
    · obtain ⟨d,hd,x,rfl,hx⟩ := ha.out
      have args : Args (L.Ready T n r) (slots d) x := by
        apply ready_args hx (m.R.trans (cap_mono le) parse)
        intro j u hu
        obtain ⟨v,w,hw⟩ := ready marked j u hu
        have row : L.row T m n w k p u v := state.1.2.2 w u v hw
        obtain ⟨_,_,_,rfl,hl⟩ := row
        exact ⟨ModelMark.Grammar.child_form hu,v,⟨w,hw⟩,hl⟩
      obtain ⟨z,hz,hc,hl⟩ := build_node hd args (m.R.trans
        (NameTrace.limit_mono _ (m.R.trans (Inside.right _ _).le le)) names)
      exact ⟨z,.inl ⟨marked,hz⟩,hc,hl⟩
    · exact ⟨_,.inr ⟨marked,rfl⟩,L.build_default T ha⟩
  obtain ⟨z,hz,hc,hl⟩ := built
  refine ⟨z,q,⟨ha.1.1.clean,ha.1.1.ne⟩,hc,
    ⟨hz,_,m.R.trans (power_mono le _) size,rfl,hl⟩,trivial,?_,?_⟩
  · exact m.R.trans hl (power_mono (Inside.left a (m.R.stream m.ind).sep).le _)
  · exact m.R.le_mul_of_pos_right _ (power_pos (a ⋄ (m.R.stream m.ind).sep) _)

noncomputable def exponent (L : Layout) (k : Nat) :=
  max (ModelTable.degree k L.cost)
    (max 14 (max (2 + (NameDescriptions.fragments L.vars).degree) L.cost))

/-- Every stream that contains a line has scale at least one token. -/
theorem scale_input (h : (m.R.stream m.ind).member p a) :
    m.M.le (m.R.emb 16) p.scale := by
  obtain ⟨r,_,_,v,rfl⟩ := h
  exact m.R.trans (Word.right_le_cat_scale m.ind _ (m.R.stream m.ind).sep)
    (Word.left_le_cat_scale m.ind _ v)

theorem limit_bound (h : m.M.le (m.R.emb 16) p.scale) (i : Nat) :
    m.M.le (m.R.mulFn (m.R.emb 256) (power m p.scale i)) (power m p.scale (2+i)) := by
  rw [Scan.power_add]
  have e := power_mono h 2
  rw [power_emb] at e
  exact m.R.mul_le_mul_right _ e

/-- Construct all bodies and store the literal key and value words.
The output proof field is unused here. Certificates can be added by
strengthening the auxiliary condition and the local extension step. -/
theorem construct (L : Layout) (T : Tallies) (k : Nat)
    (source : ∀ a, (m.R.stream m.ind).member p a → T.form m a)
    (live : (m.R.stream m.ind).member p a)
    (budget : m.M.le (power m p.scale (L.exponent k)) n) :
    let S := m.R.stream m.ind
    ∃ t : m.R.Word, m.M.le t.scale n ∧
      S.checked (fun r => L.row T m n r k p) t ∧
      (∀ w, T.markGrammar.tree.marked m n p (k+1) w ↔ ∃ b, S.lookup t w b) := by
  have ge : ∀ i, i ≤ L.exponent k → m.M.le (power m p.scale i) n :=
    fun _ h => m.R.trans (power_le_power p h) budget
  have hb := scale_input live
  have parse : m.M.le (cap p) n :=
    m.R.trans (limit_bound hb 12) (ge _ (by unfold exponent; omega))
  have names : m.M.le (NameTrace.limit (NameDescriptions.fragments L.vars) p) n :=
    m.R.trans (limit_bound hb _) (ge _ (by unfold exponent; omega))
  have size := ge L.cost (by unfold exponent; omega)
  have head : m.M.le (ModelTable.cap k L.cost m p) n :=
    ge _ (by unfold exponent; omega)
  obtain ⟨t,ht,_,_,hr,hfull,_⟩ := ModelTable.build_bounded head trivial
    (L.local_step T k source parse names size)
  exact ⟨t,ht,hr,hfull⟩

end SIT.BodyPass.Layout

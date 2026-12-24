import SIT.FragModalReplayStep
import SIT.FragWordFirst

/-!
# A single induction for chronological replay

The current prefix always ends at a separator. In one step we either
keep the finished prefix or peel a whole line from the remaining suffix.
The index increases by one while the actual scale increases by at least
one. This avoids quantifying universally over all shorter prefixes in
the induction formula. The final source line is emitted without caching.
-/
namespace SIT.FragModal.Replay
open Semantics

variable {T : Theory} {m : Model T} {pos : T.Positive}
    {L : Lines.Labels m.R.Word} {f : m.R.Word → m.R.Word}
    {p r s q a b w : m.R.Word} {C : Nat}

theorem empty_state (f : m.R.Word → m.R.Word) (C : Nat) (p : m.R.Word)
    (hs : Good pos L s) : State pos L f C p s (m.stream pos).empty s := by
  let S := m.stream pos
  have notMem (a) : ¬ S.member S.empty a := by
    rintro ⟨_,h⟩
    exact S.no_segment_empty h
  refine ⟨Pref.refl _,hs,⟨fun a ha => (notMem a ha).elim,
    fun _ _ _ _ ha => (notMem _ ha).elim⟩,?_⟩
  change m.M.le s.scale (m.R.mulFn s.scale (power m.R (m.R.emb 1) C))
  rw [power_one,m.R.mul_one]
  exact m.R.refl _

theorem State.stage {i : m.D} (st : State pos L f C p s w q) (e : Pref pos w r)
    (hb : (m.stream pos).breakAt w) (hi : w = r ∨ m.M.le i w.scale) :
    Stage pos L f C p s r i :=
  ⟨w,e.le,e,hb,hi,q,m.R.trans st.2.2.2
    (m.R.mul_le_mul_left _ (power_mono (R := m.R) e.le C)),st⟩

theorem stage_zero (f : m.R.Word → m.R.Word) (C : Nat) (p r : m.R.Word)
    (hs : Good pos L s) (d : m.D) (hd : m.M.zero d) : Stage pos L f C p s r d := by
  rw [(m.R.zero _).mp hd]
  exact (empty_state f C p hs).stage ⟨_,((m.stream pos).leftId _).symm⟩
    (Or.inl rfl) (Or.inr (m.R.least _))

theorem stage_step (h : Templates pos L f C p s) (hp : Good pos L p)
    (hr : Pref pos r p) (hb : (m.stream pos).breakAt r)
    (i j : m.D) (he : m.M.succ i j) (ih : Stage pos L f (C+C) p s r i) :
    Stage pos L f (C+C) p s r j := by
  let S := m.stream pos
  obtain ⟨w,_,hw,hb',hi,q,_,st⟩ := ih
  by_cases done : w = r
  · exact st.stage hw hb' (Or.inl done)
  have le := hi.resolve_left done
  obtain ⟨z,ez⟩ := hw
  rw [ez] at hb
  rcases FragWord.first_line (m.weak pos) (S.break_suffix hb) with rfl | ⟨a,t,ha,et⟩
  · exact (done (ez.trans (S.rightId _)).symm).elim
  have ep : Pref pos (S.push w a) r := by
    refine ⟨t,?_⟩
    change r = S.cat (S.push w a) t
    rw [ez,et,Lines.Stream.push]
    repeat rw [S.assoc]
    rfl
  obtain ⟨v,hv⟩ := extend h hp hb' ha (ep.trans hr) st
  refine hv.stage ep (S.push_break w a) (Or.inr ?_)
  rw [← (m.R.succ_iff _ _).mp he]
  apply m.R.discrete
  have le' := FragWord.Word.left_le_cat_scale (m.weak pos) w a
  exact m.R.lt_of_le_of_lt (m.R.trans le le')
    (FragWord.Word.left_lt_cat_scale (m.weak pos) _ S.sep S.nonempty)

theorem replay (library : Templates pos L f C p s)
    (source : Good pos L p) (initial : Good pos L s)
    (hr : Pref pos r p) (hb : (m.stream pos).breakAt r)
    (ind : Induct m (Stage pos L f (C+C) p s r)) :
    ∃ q, State pos L f (C+C) p s r q := by
  obtain ⟨w,le,_,_,done,q,_,st⟩ := ind (stage_zero _ _ _ _ initial)
    (stage_step library source hr hb) (m.R.addFn r.scale (m.R.emb 1))
  have e := done.resolve_right (fun hi => m.R.lt_succ _ (m.R.trans hi le))
  exact ⟨q,e ▸ st⟩

theorem terminal (library : Templates pos L f C p s)
    (source : (m.stream pos).accept L p a) (initial : Good pos L s)
    (hr : (m.stream pos).breakAt r) (he : p = (m.stream pos).push r a)
    (ind : Induct m (Stage pos L f (C+C) p s r)) :
    ∃ u, Good pos L u ∧ (m.stream pos).member u (f a) ∧
      m.M.le u.scale (limit (C+C) s p) := by
  let S := m.stream pos
  have hm := S.accept_member _ source
  have ep : Pref pos r p := by rw [he]; exact push_pref _ _
  obtain ⟨q,hq⟩ := replay library source.1 initial ep hr ind
  have seg : S.segment p r a := he.symm ▸ S.push_seg hr source.2.1
  obtain ⟨u,_,gu,mu,bu⟩ := emit library hm ep (source.1.2 _ _ seg) hq
  refine ⟨u,gu,mu,?_⟩
  rw [he]
  exact pay hq.2.2.2 bu (growth_ge (pos := pos) C u a)

/-- Append a fixed proof of the terminal implication and then literal MP. -/
theorem finish {u B : m.R.Word}
    (hu : Good pos L u) (ha : (m.stream pos).member u a)
    (hw : (m.stream pos).accept L w (arrow pos L a B)) (form : L.form B)
    (clean : (m.stream pos).clean B) :
    let S := m.stream pos
    S.accept L (S.push (S.cat u w) B) B ∧
      (S.push (S.cat u w) B).scale = m.R.mulFn u.scale
        (m.R.mulFn w.scale (weight m B)) := by
  let S := m.stream pos
  have both := S.good_cat (S.ok_mono L) hu hw.1
  exact ⟨S.accept_snoc L both clean ⟨form,Or.inr (Or.inl
    ⟨a,S.member_left ha,S.member_right hu.1 (S.accept_member L hw)⟩)⟩,
    (push_scale _ _).trans (m.R.mul_assoc _ _ _)⟩

/-- A direct output bound includes the initial proof, the fixed final
proof and the separator following the literal last formula. -/
theorem bounded {B : m.R.Word} (library : Templates pos L f C p s)
    (source : (m.stream pos).accept L p a) (initial : Good pos L s)
    (hr : (m.stream pos).breakAt r) (he : p = (m.stream pos).push r a)
    (ind : Induct m (Stage pos L f (C+C) p s r))
    (hw : (m.stream pos).accept L w (arrow pos L (f a) B))
    (form : L.form B) (clean : (m.stream pos).clean B) :
    ∃ u, (m.stream pos).accept L u B ∧
      m.M.le u.scale (m.R.mulFn (limit (C+C) s p) (m.R.mulFn w.scale (weight m B))) := by
  obtain ⟨u,hu,ha,bu⟩ := terminal library source initial hr he ind
  obtain ⟨accept,scale⟩ := finish hu ha hw form clean
  exact ⟨_,accept,scale.symm ▸ m.R.mul_le_mul_right _ bu⟩

end SIT.FragModal.Replay

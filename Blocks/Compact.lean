import Blocks.Arithmetic

/-!
# Compactness in the proof language

Henkin's witness requests in the checked finite-base completeness proof
do not depend on the base list. We keep the requests and take the
propositional union with the consequences of every finite subtheory.
This also deals with auxiliary predicate letters in fixed templates.
-/

namespace Blocks
open SIT SIT.Form SIT.Semantics SIT.FragCalc.Frame SIT.Aux

namespace Compact

variable {P : Type} [Index P] {ι : Fm → Bool} {b : List Fm}
  {X : Fm → Prop} {a z : Form P}

def Part (X : Fm → Prop) (l : List Fm) := ∀ f ∈ l, X f

theorem Part.join {l r : List Fm} (h : Part X l) (k : Part X r) :
    Part X (l ++ r) := fun f hf => (List.mem_append.mp hf).elim (h f) (k f)

def Theory (ι : Fm → Bool) (b : List Fm) (X : Fm → Prop) (a z : Form P) :=
  Henkin.union a z ∨ ∃ l, Part X l ∧ FragCalc.Provable ι (l ++ b) z

theorem finite (h : Ded ι b (Theory ι b X a) z) :
    ∃ l, Part X l ∧ ∃ n, ∀ c : List Fm, (∀ f ∈ l, f ∈ c) →
      ∀ w : World P ι (c ++ b), Henkin.Models w (Henkin.stage a n) → w.holds z := by
  induction h with
  | thm hp =>
    exact ⟨[],by simp [Part],0,fun _ _ w _ =>
      w.thm (hp.mono (fun _ ha => ha) (fun _ hf => List.mem_append_right _ hf))⟩
  | hyp h =>
    rcases h with ⟨n,hn⟩|⟨l,hl,hp⟩
    · exact ⟨[],by simp [Part],n,fun _ _ _ hm => hm _ hn⟩
    · refine ⟨l,hl,0,fun c hc w _ => w.thm (hp.mono (fun _ ha => ha) ?_)⟩
      intro f hf
      rcases List.mem_append.mp hf with ht|ht
      · exact List.mem_append_left _ (hc f ht)
      · exact List.mem_append_right _ ht
  | mp _ _ ih ia =>
    obtain ⟨l,hl,n,hn⟩ := ih
    obtain ⟨r,hr,m,hm⟩ := ia
    refine ⟨_,hl.join hr,max n m,fun c hc w hw => ?_⟩
    exact w.mp
      (hn c (fun _ h => hc _ (List.mem_append_left _ h)) w
        (fun u hu => hw u (Henkin.mono (Nat.le_max_left n m) u hu)))
      (hm c (fun _ h => hc _ (List.mem_append_right _ h)) w
        (fun u hu => hw u (Henkin.mono (Nat.le_max_right n m) u hu)))

theorem avoids (hw : a.WF) (hn : ∀ l, Part X l → ¬ FragCalc.Provable ι (l ++ b) a) :
    ¬ Ded ι b (Theory ι b X a) a := by
  intro hd
  obtain ⟨l,hl,n,hf⟩ := finite hd
  obtain ⟨w,hm⟩ := (Henkin.good_stage hw (hn l hl) n).2
  exact (w.neg a).mp (hm _ (Henkin.mono (Nat.zero_le n) _ (List.mem_singleton_self _)))
    (hf l (fun _ h => h) w hm)

theorem complete_aux (hb : ∀ f ∈ b, f.WF) (hx : ∀ f, X f → f.WF) (hw : a.WF)
    (sem : ∀ {D : Type} [Nonempty D] (M : Str D), M.Models b →
      FragCalc.Induction ι M → (∀ f, X f → M.Valid f) →
      ∀ (U : P → D → Prop) (σ : Val D), sat M U σ a) :
    ∃ l, Part X l ∧ FragCalc.Provable ι (l ++ b) a := by
  apply Classical.byContradiction
  intro h
  obtain ⟨w,hs,hno⟩ := extend
    (avoids (X := X) (ι := ι) (b := b) hw (fun l hl hp => h ⟨l,hl,hp⟩))
  have rich : Rich w := Henkin.rich (a := a) (fun z hz => hs z (.inl hz))
  have truth (l : List Fm) (hl : Part X l) :
      ∀ f : Fm, f.WF → FragCalc.Provable ι (l ++ b) f → w.model.sat w.name f := by
    intro f hf ht
    exact (sat_embed w.model w.interp w.name f).mp
      ((w.matches_model.truth rich f.embed ((wf_embed f).mpr hf)).mp
        (hs _ (.inr ⟨l,hl,FragCalc.embed_proof ht⟩)))
  have t : ∀ f : Fm, f.WF → FragCalc.Provable ι b f → w.model.sat w.name f := by
    simpa only [List.nil_append] using truth [] (by simp [Part])
  have extra : ∀ f, X f → w.model.Valid f := by
    intro f hf
    have good : ∀ u ∈ [f] ++ b, u.WF := by
      intro u hu
      rcases List.mem_append.mp hu with hv|hv
      · exact List.mem_singleton.mp hv ▸ hx f hf
      · exact hb u hv
    exact FragCalc.base_of_world good (truth [f] (by simpa [Part])) _ (by simp)
  exact hno ((w.matches_model.truth rich a hw).mpr
    (sem w.model (FragCalc.base_of_world hb t)
      (FragCalc.induction_of_world t) extra w.interp w.name))

theorem complete {a : Fm} (hb : ∀ f ∈ b, f.WF) (hx : ∀ f, X f → f.WF) (hw : a.WF)
    (sem : ∀ {D : Type} [Nonempty D] (M : Str D), M.Models b →
      FragCalc.Induction ι M → (∀ f, X f → M.Valid f) → M.Valid a) :
    ∃ l, Part X l ∧ FragCalc.Provable ι (l ++ b) a := by
  letI : Index Empty := ⟨(fun i => nomatch i), by intro i; cases i⟩
  apply complete_aux hb hx hw
  intro D _ M hm hi he U σ
  simpa only [embed_empty] using (sat_embed M U σ a).mpr (sem M hm hi he σ)

theorem compactness (hb : ∀ f ∈ b, f.WF) (hx : ∀ f, X f → f.WF)
    (finiteSat : ∀ l, Part X l →
      ∃ (D : Type) (_ : Nonempty D) (M : Str D), M.Models (l ++ b) ∧
        FragCalc.Induction ι M) :
    ∃ (D : Type) (_ : Nonempty D) (M : Str D), M.Models b ∧ FragCalc.Induction ι M ∧
      ∀ f, X f → M.Valid f := by
  apply Classical.byContradiction
  intro h
  have sem : ∀ {D : Type} [Nonempty D] (M : Str D), M.Models b →
      FragCalc.Induction ι M → (∀ f, X f → M.Valid f) → M.Valid bot :=
    fun {D} hD M hm hi he => False.elim (h ⟨D,hD,M,hm,hi,he⟩)
  obtain ⟨l,hl,hp⟩ := complete hb hx (a := bot) (ι := ι) (by trivial) sem
  obtain ⟨D,hD,M,hm,hi⟩ := finiteSat l hl
  obtain ⟨x⟩ := hD
  exact FragCalc.sound hm hi hp (fun _ => x) (fun _ => rfl)

end Compact

theorem base_good : ∀ f ∈ base, f.WF :=
  FragPresentation.extension_wf FragLengthGraph.length_wf

theorem complete {a : Fm} (hw : a.WF)
    (sem : ∀ {D : Type} [Nonempty D] (M : Str D), RelModels M → M.Valid a) :
    Proves S a := by
  obtain ⟨l,hl,hp⟩ := Compact.complete (ι := noInd) (X := PindAx)
    base_good (fun _ h => h.wf) hw (fun M hf _ hi => sem M ⟨hf,hi⟩)
  exact Only.proof hl hp

theorem provable_iff {a : Fm} (hw : a.WF) :
    Proves S a ↔ ∀ {D : Type} [Nonempty D] (M : Str D), RelModels M → M.Valid a :=
  ⟨fun h _ _ _ hm => sound hm h,complete hw⟩

end Blocks


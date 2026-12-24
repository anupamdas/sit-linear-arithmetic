import SIT.FragPosLines

/-!
# Sharp two-sided tests for the ordinary auxiliary tables

All quantified words are obtained by cuts and segment scans on the
actual table. In particular a key, its value and its location never
need a separate array of addresses.
-/
namespace SIT.FragDef
open FragBuss
variable {D : Type} {R : Ops D} {i : Nat} {H : R.Models i} {Γ : Ctx D}
    {r a b t : WFn H Γ} {F : Γ.X → H.ring.Word → Prop}
    {G : Γ.X → H.ring.Word → H.ring.Word → H.ring.Word → Prop}

local notation "St" h => FragWord.stream H.ring (H.ind.weak h)

theorem WNum.allMember (ht : WNum H Γ t) (hi : 1 ≤ i)
    (hf : ∀ {Δ : Ctx D} {s : Δ.X → Γ.X}, Ext Δ Γ s → ∀ {v : WFn H Δ},
      WNum H Δ v → Sig R Δ (fun x => F (s x) (v x))) :
    Sig R Γ (fun x => ∀ a, (St hi).member (t x) a → F x a) := by
  refine (ht.allSegment hi (F := fun x _ a => F x a) ?_).congr ?_
  · intro Δ s e q v _ hv
    exact hf e hv
  · exact fun _ => ⟨fun h a ⟨q,g⟩ => h q a g, fun h q a g => h a ⟨q,g⟩⟩

theorem WNum.eachMember (ht : WNum H Γ t) (hi : 1 ≤ i)
    (hf : ∀ {Δ : Ctx D} {s : Δ.X → Γ.X}, Ext Δ Γ s → ∀ {v : WFn H Δ},
      WNum H Δ v → Both R Δ (fun x => F (s x) (v x))) :
    Both R Γ (fun x => ∀ a, (St hi).member (t x) a → F x a) := by
  refine (ht.eachSegment hi (F := fun x _ a => F x a) ?_).congr ?_
  · intro Δ s e q v _ hv
    exact hf e hv
  · exact fun _ => ⟨fun h a ⟨q,g⟩ => h q a g, fun h q a g => h a ⟨q,g⟩⟩

theorem WNum.entry (ha : WNum H Γ a) (hi : 1 ≤ i) :
    Both R Γ (fun x => (St hi).entry (a x)) :=
  (ha.clean hi).and (ha.eq (WNum.empty H Γ)).neg

theorem WNum.store (ht : WNum H Γ t) (ha : WNum H Γ a) (hb : WNum H Γ b) (hi : 1 ≤ i) :
    WNum H Γ (fun x => (St hi).store (t x) (a x) (b x)) :=
  ((ht.push (WNum.empty H Γ) hi).push ha hi).push hb hi

theorem WNum.row (ht : WNum H Γ t) (hr : WNum H Γ r) (ha : WNum H Γ a) (hb : WNum H Γ b)
    (hi : 1 ≤ i) : Both R Γ (fun x => (St hi).row (t x) (r x) (a x) (b x)) :=
  (hr.breakAt hi).and ((ha.entry hi).and ((hb.entry hi).and
    (ht.segment ((hr.push (WNum.empty H Γ) hi).push ha hi) hb hi)))

private theorem row_parts {W : Type} (S : Lines.Stream W) {t r a b : W} (h : S.row t r a b) :
    (∃ z, t = S.cat r z) ∧ S.member t a ∧ S.member t b := by
  have hb := h.2.2.2
  have ha := S.segment_before hb (S.push_break _ _) h.2.1.1
  have hr := S.segment_before ha h.1 S.clean_empty
  obtain ⟨v,hv⟩ := hr.2.2
  rw [S.assoc,S.assoc] at hv
  exact ⟨⟨_,hv⟩,⟨_,ha⟩,⟨_,hb⟩⟩

theorem WNum.lookup (ht : WNum H Γ t) (ha : WNum H Γ a) (hb : WNum H Γ b)
    (hi : 1 ≤ i) : Both R Γ (fun x => (St hi).lookup (t x) (a x) (b x)) := by
  refine (ht.cut hi (F := fun x r _ => (St hi).row (t x) r (a x) (b x)) ?_).congr ?_
  · intro Δ s e u v hu _
    exact (ht.lift e).row hu (ha.lift e) (hb.lift e) hi
  · intro x
    constructor
    · rintro ⟨u,_,_,h⟩
      exact ⟨u,h⟩
    · rintro ⟨u,h⟩
      obtain ⟨v,eq⟩ := (row_parts _ h).1
      exact ⟨u,v,eq,h⟩

private theorem all_row_iff {W : Type} (S : Lines.Stream W) (t : W) (Q : W → W → W → Prop) :
    (∀ r z, t = S.cat r z → ∀ a, S.member t a → ∀ b, S.member t b →
      ¬ S.row t r a b ∨ Q r a b) ↔ (∀ r a b, S.row t r a b → Q r a b) := by
  constructor
  · intro f r a b hr
    obtain ⟨⟨z,eq⟩,ha,hb⟩ := row_parts _ hr
    exact (f r z eq a ha b hb).resolve_left (fun n => n hr)
  · intro f r _ _ a _ b _
    by_cases h : S.row t r a b
    · exact Or.inr (f r a b h)
    · exact Or.inl h

theorem WNum.allRow (ht : WNum H Γ t) (hi : 1 ≤ i)
    (hg : ∀ {Δ : Ctx D} {s : Δ.X → Γ.X}, Ext Δ Γ s → ∀ {r a b : WFn H Δ},
      WNum H Δ r → WNum H Δ a → WNum H Δ b → Sig R Δ (fun x => G (s x) (r x) (a x) (b x))) :
    Sig R Γ (fun x => ∀ r a b, (St hi).row (t x) r a b → G x r a b) := by
  refine Sig.congr ?_ (fun x => all_row_iff (St hi) (t x) (G x))
  apply ht.allCut hi
  intro Δ s e r z hr _
  apply (ht.lift e).allMember hi
  intro Θ u f a ha
  apply (ht.lift (e.comp f)).allMember hi
  intro Ξ v g b hb
  have er := (e.comp f).comp g
  have row := (ht.lift er).row (hr.lift (f.comp g)) (ha.lift g) hb hi
  exact row.no.or (hg er (hr.lift (f.comp g)) (ha.lift g) hb)

theorem WNum.eachRow (ht : WNum H Γ t) (hi : 1 ≤ i)
    (hg : ∀ {Δ : Ctx D} {s : Δ.X → Γ.X}, Ext Δ Γ s → ∀ {r a b : WFn H Δ},
      WNum H Δ r → WNum H Δ a → WNum H Δ b → Both R Δ (fun x => G (s x) (r x) (a x) (b x))) :
    Both R Γ (fun x => ∀ r a b, (St hi).row (t x) r a b → G x r a b) := by
  refine Both.congr ?_ (fun x => all_row_iff (St hi) (t x) (G x))
  apply ht.eachCut hi
  intro Δ s e r z hr _
  apply (ht.lift e).eachMember hi
  intro Θ u f a ha
  apply (ht.lift (e.comp f)).eachMember hi
  intro Ξ v g b hb
  have er := (e.comp f).comp g
  have row := (ht.lift er).row (hr.lift (f.comp g)) (ha.lift g) hb hi
  exact row.neg.or (hg er (hr.lift (f.comp g)) (ha.lift g) hb)

theorem WNum.uniqueKeys (ht : WNum H Γ t) (hi : 1 ≤ i) :
    Both R Γ (fun x => (St hi).uniqueKeys (t x)) := by
  refine (ht.eachRow hi (G := fun x r a b =>
    ∀ s c d, (St hi).row (t x) s c d → a = c → r = s ∧ b = d) ?_).congr ?_
  · intro Δ s e r a b hr ha hb
    apply (ht.lift e).eachRow hi
    intro Θ u f q c d hq hc hd
    exact ((ha.lift f).eq hc).imp (((hr.lift f).eq hq).and ((hb.lift f).eq hd))
  · intro x
    constructor
    · exact fun h r s a b c g k => h r a b g s a c k rfl
    · rintro h r a b g s _ d k rfl
      exact h r s a b d g k

theorem WNum.checked (ht : WNum H Γ t) (hi : 1 ≤ i)
    (hg : ∀ {Δ : Ctx D} {s : Δ.X → Γ.X}, Ext Δ Γ s → ∀ {r a b : WFn H Δ},
      WNum H Δ r → WNum H Δ a → WNum H Δ b → Sig R Δ (fun x => G (s x) (r x) (a x) (b x))) :
    Sig R Γ (fun x => (St hi).checked (G x) (t x)) :=
  (ht.breakAt hi).yes.and ((ht.uniqueKeys hi).yes.and (ht.allRow hi (G := G) hg))

theorem WNum.allLookup (ht : WNum H Γ t) (ha : WNum H Γ a) (hi : 1 ≤ i)
    (hf : ∀ {Δ : Ctx D} {s : Δ.X → Γ.X}, Ext Δ Γ s → ∀ {v : WFn H Δ},
      WNum H Δ v → Sig R Δ (fun x => F (s x) (v x))) :
    Sig R Γ (fun x => ∀ b, (St hi).lookup (t x) (a x) b → F x b) := by
  refine (ht.allRow hi (G := fun x _ c b => a x ≠ c ∨ F x b) ?_).congr ?_
  · intro Δ s e r c b _ hc hb
    exact ((ha.lift e).eq hc).no.or (hf e hb)
  · intro x
    constructor
    · rintro h b ⟨r,q⟩
      exact (h r _ b q).resolve_left (fun n => n rfl)
    · intro h r c b hr
      by_cases e : a x = c
      · subst c
        exact Or.inr (h b ⟨r,hr⟩)
      · exact Or.inl e

theorem WNum.eachLookup (ht : WNum H Γ t) (ha : WNum H Γ a) (hi : 1 ≤ i)
    (hf : ∀ {Δ : Ctx D} {s : Δ.X → Γ.X}, Ext Δ Γ s → ∀ {v : WFn H Δ},
      WNum H Δ v → Both R Δ (fun x => F (s x) (v x))) :
    Both R Γ (fun x => ∀ b, (St hi).lookup (t x) (a x) b → F x b) := by
  refine (ht.eachRow hi (G := fun x _ c b => a x = c → F x b) ?_).congr ?_
  · intro Δ s e r c b _ hc hb
    exact ((ha.lift e).eq hc).imp (hf e hb)
  · intro x
    constructor
    · rintro h b ⟨r,q⟩
      exact h r _ b q rfl
    · rintro h r _ b hr rfl
      exact h b ⟨r,hr⟩

theorem WNum.hasLookup (ht : WNum H Γ t) (ha : WNum H Γ a) (hi : 1 ≤ i) :
    Both R Γ (fun x => ∃ b, (St hi).lookup (t x) (a x) b) := by
  refine (ht.eachRow hi (G := fun x _ c _ => a x ≠ c) ?_).neg.congr ?_
  · intro Δ s e r c b _ hc _
    exact ((ha.lift e).eq hc).neg
  · intro x
    constructor
    · intro n
      apply Classical.byContradiction
      intro h
      apply n
      rintro r _ b hr rfl
      exact h ⟨b,r,hr⟩
    · rintro ⟨b,r,hr⟩ n
      exact n r _ b hr rfl

end SIT.FragDef

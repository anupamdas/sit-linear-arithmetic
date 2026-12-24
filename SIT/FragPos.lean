import SIT.FragDefWord
import SIT.FragLengthSize
import SIT.FragWordLineScale

/-!
# Two-sided definability of cuts in a word

An arbitrary cut is witnessed by an ordinary bounded existential pair of
words. For a universal scan, only the *position* needs to be quantified
universally. It is sharply bounded by the binary length of the word code.
For every legal position a cut exists, and the two words are unique.
This keeps the whole scan in the first existential level, including when
the predicate at each position is only one-sided.
-/
namespace SIT.FragDef
open FragBuss
variable {D : Type} {R : Ops D} {i : Nat} {H : R.Models i} {Γ : Ctx D}
    {p : WFn H Γ} {F : Γ.X → H.ring.Word → H.ring.Word → Prop}

theorem WNum.someCut (hp : WNum H Γ p) (hi : 1 ≤ i)
    (hf : ∀ {Δ : Ctx D} {r : Δ.X → Γ.X}, Ext Δ Γ r → ∀ {u v : WFn H Δ},
      WNum H Δ u → WNum H Δ v → Sig R Δ (fun x => F (r x) (u x) (v x))) :
    Sig R Γ (fun x => ∃ u v, p x = FragWord.Word.cat (H.ind.weak hi) u v ∧ F x u v) := by
  refine Sig.congr (P := fun x => ∃ u, R.le u.scale (p x).scale ∧
    ∃ v, R.le v.scale (p x).scale ∧ p x = FragWord.Word.cat (H.ind.weak hi) u v ∧ F x u v) ?_ ?_
  · apply hp.scale.exWord H hi
    intro Δ r e u hu
    apply (hp.scale.lift e).exWord H hi
    intro Θ s d v hv
    exact ((hp.lift (e.comp d)).eq ((hu.lift d).cat hv hi)).yes.and (hf (e.comp d) (hu.lift d) hv)
  · intro x
    constructor
    · rintro ⟨u,_,v,_,h⟩
      exact ⟨u,v,h⟩
    · rintro ⟨u,v,h,hf'⟩
      refine ⟨u,?_,v,?_,h,hf'⟩ <;> rw [h]
      · exact FragWord.Word.left_le_cat_scale (H.ind.weak hi) u v
      · exact FragWord.Word.right_le_cat_scale (H.ind.weak hi) u v

theorem WNum.allCut (hp : WNum H Γ p) (hi : 1 ≤ i)
    (hf : ∀ {Δ : Ctx D} {r : Δ.X → Γ.X}, Ext Δ Γ r → ∀ {u v : WFn H Δ},
      WNum H Δ u → WNum H Δ v → Sig R Δ (fun x => F (r x) (u x) (v x))) :
    Sig R Γ (fun x => ∀ u v, p x = FragWord.Word.cat (H.ind.weak hi) u v → F x u v) := by
  let test (x : Γ.X) (j : D) := ¬R.le j (H.size (p x)) ∨
      ∃ u v, p x = FragWord.Word.cat (H.ind.weak hi) u v ∧ H.size u = j ∧ F x u v
  refine (hp.code.allPos (F := test) ?_).congr ?_
  · apply ((Num.last R Γ).le (hp.size.lift Γ.ext)).no.or
    apply (hp.lift Γ.ext).someCut hi (F := fun (x : Γ.push.X) u v => H.size u = x.2 ∧ F x.1 u v)
    intro Δ r e u v hu hv
    exact (hu.size.eq ((Num.last R Γ).lift e)).yes.and (hf (Γ.ext.comp e) hu hv)
  · intro x
    constructor
    · intro h u v eq
      have le : R.le (H.size u) (H.size (p x)) := by
        rw [H.size_le hi,eq]
        exact FragWord.Word.left_le_cat_scale (H.ind.weak hi) u v
      obtain ⟨a,b,ab,eqs,hf'⟩ :=
        (h (H.size u) (H.ring.trans le (H.size_bound hi (p x)))).resolve_left (fun n => n le)
      obtain ⟨rfl,rfl⟩ := FragWord.Word.same_cut (H.ind.weak hi)
        (ab.symm.trans eq) ((H.size_eq hi a u).mp eqs)
      exact hf'
    · intro h j _
      by_cases le : R.le j (H.size (p x))
      · obtain ⟨u,v,eq,hs⟩ := H.size_cut hi _ le
        exact Or.inr ⟨u,v,eq,hs,h u v eq⟩
      · exact Or.inl le

theorem WNum.cut (hp : WNum H Γ p) (hi : 1 ≤ i)
    (hf : ∀ {Δ : Ctx D} {r : Δ.X → Γ.X}, Ext Δ Γ r → ∀ {u v : WFn H Δ},
      WNum H Δ u → WNum H Δ v → Both R Δ (fun x => F (r x) (u x) (v x))) :
    Both R Γ (fun x => ∃ u v, p x = FragWord.Word.cat (H.ind.weak hi) u v ∧ F x u v) := by
  constructor
  · exact hp.someCut hi (F := F) (fun {_ _} e {_ _} hu hv => (hf e hu hv).yes)
  · exact (hp.allCut hi (F := fun x u v => ¬F x u v)
      (fun {_ _} e {_ _} hu hv => (hf e hu hv).no)).congr (fun _ => by simp)

theorem WNum.eachCut (hp : WNum H Γ p) (hi : 1 ≤ i)
    (hf : ∀ {Δ : Ctx D} {r : Δ.X → Γ.X}, Ext Δ Γ r → ∀ {u v : WFn H Δ},
      WNum H Δ u → WNum H Δ v → Both R Δ (fun x => F (r x) (u x) (v x))) :
    Both R Γ (fun x => ∀ u v, p x = FragWord.Word.cat (H.ind.weak hi) u v → F x u v) :=
  (hp.cut hi (F := fun x u v => ¬F x u v)
    (fun {_ _} e {_ _} hu hv => (hf e hu hv).neg)).neg.congr (fun _ => by simp)

theorem WNum.subword (hp : WNum H Γ p) (hi : 1 ≤ i)
    {G : Γ.X → H.ring.Word → H.ring.Word → H.ring.Word → Prop}
    (hg : ∀ {Δ : Ctx D} {r : Δ.X → Γ.X}, Ext Δ Γ r → ∀ {u a v : WFn H Δ},
      WNum H Δ u → WNum H Δ a → WNum H Δ v → Both R Δ (fun x => G (r x) (u x) (a x) (v x))) :
    Both R Γ (fun x => ∃ u a v, p x =
      FragWord.Word.cat (H.ind.weak hi) (FragWord.Word.cat (H.ind.weak hi) u a) v ∧ G x u a v) := by
  refine (hp.cut hi (F := fun x b v => ∃ u a, b = FragWord.Word.cat (H.ind.weak hi) u a ∧
    G x u a v) ?_).congr ?_
  · intro Δ r e b v hb hv
    apply hb.cut hi (F := fun x u a => G (r x) u a (v x))
    intro Θ s d u a hu ha
    exact hg (e.comp d) hu ha (hv.lift d)
  · intro x
    constructor
    · rintro ⟨_,v,h,u,a,rfl,g⟩
      exact ⟨u,a,v,h,g⟩
    · rintro ⟨u,a,v,h,g⟩
      exact ⟨_,v,h,u,a,rfl,g⟩

end SIT.FragDef

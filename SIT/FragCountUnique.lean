import SIT.FragCountAPI

/-!
# Uniqueness of a packed trace

No induction over the collection of all possible tables is needed.
Compare two fixed tables by induction on their common initial segment.
The formula only states existence of a common digit at the current slot.
-/
namespace SIT.FragCount
open FragBuss FragDef Semantics
variable {D : Type} {R : Ops D} {i : Nat} {H : R.Models i}
    {C n a d b b' t u : D} {S : Rule D}

theorem Rows.unique (hi : 1 ≤ i) (r : Rows H C n S a d b) (s : Rows H C n S a d b')
    (f : ∀ {j x y z}, S j x y → S j x z → y = z) : b = b' := by
  obtain ⟨ld,t,_,_,ta,tb,ht⟩ := r
  obtain ⟨_,u,_,_,ua,ub,hu⟩ := s
  apply Ctx.withNum (R := R) (Ctx.start R) C
  intro g _ _ _ _ h _ hC
  apply Ctx.withNum (R := R) h n
  intro g' _ e _ _ h' _ hn
  apply Ctx.withNum (R := R) h' d
  intro g'' _ e' _ _ h'' _ hd
  apply Ctx.withNum (R := R) h'' t
  intro g''' _ e'' _ _ h''' _ ht'
  apply Ctx.withNum (R := R) h''' u
  intro Γ _ e''' σ x hx _ hu'
  let A (k : D) := R.le k d → ∃ v, R.le v t ∧ Fetch H C n t k v ∧ Fetch H C n u k v
  have sig : Sig R Γ.push (fun y => A y.2) := by
    have v := Num.last R Γ
    have ek := e'''.comp Γ.ext
    have hD := hd.lift (e''.comp ek)
    have hN := hn.lift (e'.comp (e''.comp ek))
    have hc := hC.lift (e.comp (e'.comp (e''.comp ek)))
    have ht1 := ht'.lift ek
    have hu1 := hu'.lift Γ.ext
    refine Sig.congr ((v.le hD).no.or (ht1.bind
      (F := fun y w => Fetch H C n t y.2 w ∧ Fetch H C n u y.2 w) ?_)) ?_
    · intro Δ r g w hw
      exact ((ht1.lift g).fetch (hc.lift g) (hN.lift g) (v.lift g) hw H).and
        ((hu1.lift g).fetch (hc.lift g) (hN.lift g) (v.lift g) hw H)
    · intro y
      by_cases l : R.le y.2 d <;> simp [A,l]
  have step (k : D) (a : A k) : A (R.succ k) := by
    intro l
    have lt : H.ring.LT k d := by
      rw [H.ring.lt_iff,H.add_eq,H.emb_one]
      exact l
    have le := H.ring.le_of_lt lt
    obtain ⟨v,_,tv,uv⟩ := a le
    obtain ⟨x,_,y,_,tx,ty,sy⟩ := ht k (H.ring.trans le ld) lt
    obtain ⟨x',_,z,_,ux,uz,sz⟩ := hu k (H.ring.trans le ld) lt
    rw [tx.unique tv] at sy
    rw [ux.unique uv] at sz
    rw [f sy sz] at ty
    exact ⟨_,ty.le,ty,uz⟩
  obtain ⟨_,_,v,w⟩ := FragDef.induct H hi hx (F := fun _ => A) sig
    (fun _ => ⟨_,ta.le,ta,ua⟩) step d (H.ring.refl _)
  exact (tb.unique v).trans (w.unique ub)

end SIT.FragCount

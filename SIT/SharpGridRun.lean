import SIT.SharpGridTape

/-! The induction variable is a row boundary. No proof prefix is
stored or quantified over apart from literal cuts of the fixed output. -/
namespace SIT.Sharp.GridTape
open FragDef Semantics
variable {m : World} {Γ Δ : Ctx m.D} {σ : Val m.D} {x : Γ.X}
  {z n w s i j k d : m.D} {v u p q : m.R.Word} {T A : m.D → m.R.Word → Prop}

private def Progress (m : World) (n w : m.D) (C : m.D → m.D → Prop)
    (q : m.R.Word) (A : m.D → m.R.Word → Prop) (s : m.D) :=
  m.O.le s n → ∃ p t, q=p ⋄ t ∧ C (m.O.mul s w) (m.h.size p) ∧ A s p

private theorem progress_def {C : m.D → m.D → Prop}
    (hn : Num m.O Γ (fun _ => n)) (hw : Num m.O Γ (fun _ => w))
    (hc : RuleDef m.O Γ (fun _ => C)) (hq : Counted m Γ (fun _ => q))
    (ha : Invariant m Γ A) :
    Pred m.O Γ.push (fun y => Progress m n w C q A y.2) := by
  have hs := Num.last m.O Γ
  unfold Progress
  apply (hs.leS (hn.lift Γ.ext)).imp
  apply (hq.lift Γ.ext).cut (F:=fun (y : Γ.push.X) p _ => C (m.O.mul y.2 w) (m.h.size p) ∧ A y.2 p)
  intro Δ r e p t hp _
  have u := Γ.ext.comp e
  exact (hc u ((hs.lift e).mul (hw.lift u)) hp.toWordDef.size).and (ha u (hs.lift e) hp)

theorem Plan.run (p0 : Plan m n w T) (hx : Γ.sat σ x)
    (hz : Num m.O Γ (fun _ => z)) (hn : Num m.O Γ (fun _ => n))
    (hw : Num m.O Γ (fun _ => w)) (rt : Reader m Γ T) (ha : Invariant m Γ A)
    (cap : m.O.le (m.O.mul n w) (m.O.len z)) (small : m.O.le n (m.O.len z))
    (nz : m.O.len z ≠ m.O.zero)
    (start : A m.O.zero m.stream.empty)
    (step : ∀ s p v, m.R.LT s n → T s v → A s p → A (m.O.succ s) (p ⋄ v)) :
    ∃ q, m.O.le (m.h.size q) (m.O.mul n w) ∧ A n q := by
  apply withCompacted (m:=m) (P:=fun _ => Keep m z n w T) (F:=fun _ => Tok m z n w T)
    hx hz (hn.mul hw) (Keep.defn hz hn hw rt) (Tok.defn hz hn hw rt) cap nz (p0.digits z)
  intro Δ f e τ y hy _ q C _ hc comp
  apply Counted.withWord (m:=m) hy q
  intro Θ g r ν t ht hq
  have er := e.comp r
  have ha' : Invariant m Θ A := fun {_ _} h => ha (er.comp h)
  have hf := progress_def (hn.lift er) (hw.lift er) (hc.lift r) hq ha'
  have first : Progress m n w C q A m.O.zero := by
    intro _
    refine ⟨_,q,(leftId _).symm,?_,start⟩
    rw [m.h.discrete.mul_comm,m.h.discrete.mul_zero,size_empty,m.h.emb_zero]
    exact comp.rank.zero
  have next (s) (ih : Progress m n w C q A s) : Progress m n w C q A (m.O.succ s) := by
    intro le
    have lt : m.R.LT s n := succ_not_le m.h le
    obtain ⟨p,t,e,c,h⟩ := ih (m.R.le_of_lt lt)
    obtain ⟨v,hv⟩ := p0.total s lt
    obtain ⟨⟨p',u,e',len⟩,advance⟩ := p0.read cap small comp lt hv c
    have eq := (FragWord.Word.same_cut m.ind (e'.symm.trans e) ((size_eq ..).mp len)).1
    subst p'
    refine ⟨_,u,e'.trans (assoc ..).symm,?_,step _ _ _ lt hv h⟩
    rw [size_cat,m.h.add_eq]
    exact advance
  have all := induct m.h (F:=fun _ => Progress m n w C q A) ht hf first next
  obtain ⟨p,t,e,c,h⟩ := all n (m.h.discrete.refl _)
  have len := comp.rank.unique (m.h.discrete.refl _) c comp.size
  exact ⟨_,len.symm ▸ comp.length,h⟩

end SIT.Sharp.GridTape

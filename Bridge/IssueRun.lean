import Bridge.Issue

/-! # Recovering literal name certificates from a comparison band -/
namespace SIT.Sharp.Recast.Names
variable [View]
open FragDef Semantics Build Padded Sharp.Padded
noncomputable section
variable {m : World} {Γ : Ctx m.D} {p B q out : m.R.Word} {H : Request m → Prop}
    {d : Nat} {W : List Nat} {u : Data p d W} {i j a b N : m.D} {t : Request m}
    {σ : Val m.D} {x : Γ.X} {C tok : m.D → m.D → Prop} {keep : m.D → Prop}

theorem Seen.answered (hi : Scanned u t.1 i) (hj : Scanned u t.2 j)
    (h : Seen W m u.nameCap u.block u.side i j q) : Answered u t q := by
  obtain ⟨v,hv,w,hw,l,r,s⟩ := h
  have first : u.name t.1 (wrappedWord W v) := ⟨_,hi.1,hi.2,hv⟩
  have second : u.name t.2 (wrappedWord W w) := ⟨_,hj.1,hj.2,hw⟩
  have single : Build.Functional u.name := Graph.functional u.names W
  constructor
  · intro X hx
    rw [single hx first]
    exact l _ (truth_eq _ |>.trans hi.1.zero_iff).symm
  · intro Y hy
    rw [single hy second]
    exact r _ (truth_eq _ |>.trans hj.1.zero_iff).symm
  · intro X Y hx hy ne
    rw [single hx first,single hy second]
    exact s (fun eq => ne (hi.1.inj (eq.symm ▸ hj.1)))

theorem issue_run (g : Programs W) (hx : Γ.sat σ x) (hr : u.Readers Γ)
    (hout : Counted m Γ (fun _ => out)) (hc : RuleDef m.O Γ (fun _ => C))
    (h : Asked B H) (hp : m.O.le (m.h.size B) (m.O.len p.code))
    (comp : Compacted m N keep tok C out) (copy : Copies m N keep tok (issue g u H a b))
    (pref : Pref q out) (st : C a (m.h.size q)) (good : Recast.Good q) :
    ∃ v, Pref v out ∧ C b (m.h.size v) ∧ Pref q v ∧ Recast.Good v ∧ ∀ r, H r → Answered u r v := by
  obtain ⟨r,f,i,j,si,sj,_,_,eq⟩ := h.layout g u a b hp
  rw [eq] at copy
  have ready : Programs.Ready m u.nameCap u.block u.side i j := ⟨u.names,si.2,sj.2⟩
  apply Ctx.withNum (R := m.O) hx i
  intro Δ _ e _ _ hy _ hi
  apply Ctx.withNum (R := m.O) hy j
  intro Θ _ l _ _ hz _ hj
  apply Ctx.withNum (R := m.O) hz a
  intro Ψ _ b _ _ ht _ ha
  let s := l.comp b
  let k := e.comp s
  have n := ((hi.lift s).add (hj.lift b)).len.succ
  have inv : GridTape.Invariant m Ψ (Programs.State W m u.nameCap u.block u.side i j) :=
    Programs.invariant (hr.nameCap.lift k) (hr.block.lift k) (hr.side.lift k)
      (hi.lift s) (hj.lift b) ready W
  obtain ⟨v,pv,c,pre,fin⟩ := group_run ht (hout.lift k) (hc.lift k)
    ha n ((Num.emb m.h Ψ g.rate).mul n) inv (g.plan ready) comp copy pref st
    (Programs.State.begin W _ _ _ _ _ good) (fun _ _ v _ hv ih => g.step ready v hv ih)
  have done := fin.finish
  refine ⟨v,pv,c,pre,done.1,?_⟩
  intro t ht
  cases h.single f ht
  exact Seen.answered si sj done.2

end
end SIT.Sharp.Recast.Names

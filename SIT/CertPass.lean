import SIT.CertDef

/-!
# The first-pass invariant with an actual ordinary output proof

The proof stream and the description table advance together. An inner
credit bound on the stream leaves room for its syntax scan under the
outer numerical cap. The only proof-generation premise is emission of
one selected line at the current key, with access to all previous lines.
-/
namespace SIT.NodeCert
open Semantics RingOps UniformB Scan OrdinaryH NodeLayout
open Param (Model Ctx Fun WFun)
open Scan.Grammar (counts)
open SIT.WordReplay

variable {m : Model} {n : m.D} {p a b t q : m.R.Word}
  {Γ : Ctx} {lim : Fun Γ} {w r u : WFun Γ} {W : List Nat} {d C : Nat}

noncomputable def rate (W : List Nat) (C : Nat) := max (layout W).cost (C+C+C)
noncomputable def degree (W : List Nat) (d C : Nat) :=
  max (NodeLayout.degree W d) (max (ModelTable.degree d (rate W C))
    (2 + ModelTable.degree d (rate W C) * 12))

abbrev tree := counts.markGrammar.tree

def Reserve (d K : Nat) (n : m.D) (p t q : m.R.Word) : Prop :=
  ∃ u, m.M.le u n ∧ ModelTable.cap d K m p = u ∧
    tree.paid m n p (K+2) (ModelMark.paths (d+1))
      (ModelTable.pending tree d m n p t) q u

def Invariant (d K : Nat) (n : m.D) (p t q : m.R.Word) :=
  (m.M.le (Scan.cap q) n ∧ Good (labels m) q) ∧ Certified t q ∧ Reserve d K n p t q

theorem invariant_def (d K : Nat) (c : Constants Γ) (hn : Num Γ lim)
    (hp : WNum Γ w) (ht : WNum Γ r) (hq : WNum Γ u) :
    Pred Γ (fun m e => Invariant d K (lim m e) (w m e) (r m e) (u m e)) := by
  unfold Invariant Reserve
  refine (good_def c hn hq).and ((certified_def c ht hq).and ?_)
  apply Pred.bex hn
  intro Δ ρ f v hv
  refine (hv.scanPower (hp.lift f) (c.lift f) (ModelTable.degree d K)).and ?_
  refine tree.paid_def _ _ (c.lift f) (hn.lift f) (hp.lift f) ?_ (hq.lift f) hv
  intro Θ τ g a ha
  exact ModelTable.pending_def tree d c hn hp ht (f.comp g) ha

def spec (W : List Nat) (d C : Nat) : ModelTable.Spec where
  row := (typedSpec W d).row
  row_def := (typedSpec W d).row_def
  aux _ n p t q := Invariant d (rate W C) n p t q
  aux_def := invariant_def d (rate W C)

theorem reserve_scan (live : (m.R.stream m.ind).member p a)
    (budget : m.M.le (power m p.scale (degree W d C)) n)
    (h : Reserve d (rate W C) n p t q) : m.M.le (Scan.cap q) n := by
  obtain ⟨_,_,rfl,h⟩ := h
  have le := power_mono (ModelMark.Tree.paid_bound h) 12
  unfold ModelTable.cap at le
  rw [NodeLayout.power_power] at le
  exact m.R.trans (m.R.mul_le_mul_left _ le)
    (m.R.trans (BodyPass.Layout.limit_bound (BodyPass.Layout.scale_input live) _)
      (m.R.trans (power_le_power p
        (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))) budget))

theorem budget_credit (budget : m.M.le (power m p.scale (degree W d C)) n) :
    m.M.le (ModelTable.cap d (rate W C) m p) n :=
  m.R.trans (power_le_power p
    (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))) budget

theorem init (live : (m.R.stream m.ind).member p a)
    (budget : m.M.le (power m p.scale (degree W d C)) n) :
    (spec W d C).aux m n p (m.R.stream m.ind).empty (m.R.stream m.ind).empty := by
  let S := m.R.stream m.ind
  have h : Reserve d (rate W C) n p S.empty S.empty :=
    ⟨_,budget_credit budget,rfl,ModelMark.Tree.paid_init _ _ (fun _ g => g.1)⟩
  exact ⟨⟨reserve_scan live budget h,S.good_empty⟩,fun _ _ f => (S.no_lookup_empty f).elim,h⟩

/-- One selected certificate at a time. The input table is the strict
prefix. The current key and description pass the concrete local rule. -/
def EmitOne (W : List Nat) (d C : Nat) (m : Model) (n : m.D) (p : m.R.Word) :=
  let S := m.R.stream m.ind
  ∀ a t q b, tree.marked m n p (d+1) a →
    S.checked ((typedSpec W d).row m n p) t →
    (typedSpec W d).row m n p t a b →
    Good (labels m) q → Certified t q →
    ∀ F, Selected a F → Emits (labels m) C q a (line F b)

theorem Certified.extend {v : m.R.Word} (h : Certified t q) (e : Pref q v) :
    Certified t v := fun a b l F j => pref_member e (h a b l F j)

theorem optional {F : Fm} (hq : Good (labels m) q)
    (h : Selected a F → Emits (labels m) C q a (line F b)) :
    ∃ v, Pref q v ∧ Good (labels m) v ∧
      (Selected a F → (m.R.stream m.ind).member v (line F b)) ∧
      m.M.le v.scale (growth C q a) := by
  by_cases e : Selected a F
  · obtain ⟨v,l,g,z,c⟩ := h e
    exact ⟨v,l,g,fun _ => z,c⟩
  · exact ⟨q,Pref.refl _,hq,fun f => (e f).elim,growth_ge ..⟩

theorem emit_three (emit : EmitOne W d C m n p)
    (ha : tree.marked m n p (d+1) a)
    (ht : (m.R.stream m.ind).checked ((typedSpec W d).row m n p) t)
    (hb : (typedSpec W d).row m n p t a b)
    (ea : (m.R.stream m.ind).entry a) (eb : (m.R.stream m.ind).entry b)
    (hq : Good (labels m) q) (h : Certified t q) :
    let S := m.R.stream m.ind
    ∃ v, Good (labels m) v ∧ Certified (S.store t a b) v ∧
      m.M.le v.scale (growth (C+C+C) q a) := by
  let S := m.R.stream m.ind
  obtain ⟨u,eu,gu,mu,cu⟩ := emit a t q b ha ht hb hq h _ (.inl rfl)
  obtain ⟨v,ev,gv,mv,cv⟩ := optional gu
    (emit a t u b ha ht hb gu (h.extend eu) bdTest)
  have qv := trans eu ev
  obtain ⟨z,ez,gz,mz,cz⟩ := optional gv
    (emit a t v b ha ht hb gv (h.extend qv) absTest)
  refine ⟨z,gz,?_,growth_chain (growth_chain cu cv) cz⟩
  intro x y l F sel
  rcases (S.lookup_store_iff ht.1 ea eb).mp l with l|⟨rfl,rfl⟩
  · exact (h.extend (trans qv ez)) x y l F sel
  rcases sel with rfl|⟨hbd,rfl⟩|⟨hab,rfl⟩
  · exact pref_member (trans ev ez) mu
  · exact pref_member ez (mv (.inr (.inl ⟨hbd,rfl⟩)))
  · exact mz (.inr (.inr ⟨hab,rfl⟩))

theorem step (live : (m.R.stream m.ind).member p a)
    (source : ∀ x, (m.R.stream m.ind).member p x → counts.form m x)
    (budget : m.M.le (power m p.scale (degree W d C)) n)
    (emit : EmitOne W d C m n p) :
    ModelTable.LocalStep tree d (rate W C) (spec W d C) m n p := by
  let S := m.R.stream m.ind
  intro x r q hx h ready
  have initT := (NodeLayout.typed_step W d source live
    (m.R.trans (power_le_power p (Nat.le_max_left _ _)) budget)).2
  have plain : ModelTable.State tree d (typedSpec W d) m n p x.code r q :=
    ⟨h.1,h.2.1,h.2.2.1,trivial⟩
  obtain ⟨b,_,ea,eb,row,_,size,_⟩ := initT x r q hx plain ready
  have aux : Invariant d (rate W C) n p r q := h.2.2.2
  obtain ⟨z,gz,cert,cz⟩ := emit_three emit hx h.1 row ea eb aux.1.2 aux.2.1
  have hl : C+C+C ≤ rate W C + 3 :=
    Nat.le_trans (Nat.le_max_right _ _) (Nat.le_add_right _ _)
  have cost : m.M.le z.scale (growth (rate W C+3) q x) :=
    m.R.trans cz (m.R.mul_le_mul_left _ (power_le_power (x ⋄ S.sep) hl))
  have pn : ModelTable.pending tree d m n p r x :=
    ⟨hx,fun ⟨u,hu⟩ => ModelTable.fresh h u hu⟩
  have sub (c : m.R.Word) (hc : ModelTable.pending tree d m n p (S.store r x b) c) :
      ModelTable.pending tree d m n p r c ∧ c ≠ x := by
    refine ⟨⟨hc.1,?_⟩,?_⟩
    · rintro ⟨u,hu⟩
      exact hc.2 ⟨u,(S.lookup_store_iff h.1.1 ea eb).mpr (Or.inl hu)⟩
    · intro he
      exact hc.2 ⟨b,(S.lookup_store_iff h.1.1 ea eb).mpr (Or.inr ⟨he,rfl⟩)⟩
  obtain ⟨u,le,he,old⟩ := aux.2.2
  have new : Reserve d (rate W C) n p (S.store r x b) z :=
    ⟨u,le,he,ModelMark.Tree.paid_step old pn (ModelMark.Tree.marked_bound hx) sub cost⟩
  refine ⟨b,z,ea,eb,row,⟨⟨reserve_scan live budget new,gz⟩,cert,new⟩,?_,cost⟩
  exact m.R.trans size (power_le_power (x ⋄ S.sep) (Nat.le_max_left _ _))

end SIT.NodeCert

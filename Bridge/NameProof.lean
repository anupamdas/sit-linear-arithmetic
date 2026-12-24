import Bridge.Digit

/-!
# Fixed proofs about binary name descriptions in polynomial induction
-/
namespace SIT.Sharp.Recast.NameProof
open Form Semantics QNames
variable [View]
section
variable {m : Outside} {b c z : Bool} {p q : m.D → Prop}

theorem state_next (h : State m z p) (b : Bool) :
    State m (z && !b) (Next m b p) := by
  obtain ⟨a,ha⟩ := h.1
  obtain ⟨y,hy⟩ := name_total (h.2 a ha).1 b
  refine ⟨⟨y,a,hy,ha⟩,?_⟩
  rintro x ⟨u,d,hu⟩
  obtain ⟨_,hz,hf⟩ := h.2 u hu
  refine ⟨typed d,?_,?_⟩
  · have d0 : Digit m false (m.v (m.J.R.emb 17)) (m.v (m.J.R.emb 17)) := digit_standard m false 0
    simp only [Bool.and_eq_true,Bool.not_eq_true']
    constructor
    · rintro rfl
      obtain ⟨e,f⟩ := digit_injective d d0
      exact ⟨hz.mp e,f⟩
    · rintro ⟨e,rfl⟩
      rw [hz.mpr e] at d
      exact digit_unique d d0
  · rintro w ⟨v,d',hv⟩
    rw [hf v hv] at d
    exact digit_unique d d'

variable {U : Bool → m.D → Prop} {σ : Val m.D}

theorem sat_cert (m : Outside) (U : Bool → m.D → Prop) (z : Bool) (σ : Val m.D)
    {p : m.D → Prop} {A : QNames.Family} (ha : ∀ σ j, Aux.sat m.M U σ (A j) ↔ p (σ j)) :
    Aux.sat m.M U σ (cert z A) ↔ State m z p := by
  simp only [cert,Aux.sat_conj,Aux.sat_ex,Aux.sat,Aux.sat_embed,
    ha,sat_name m,sat_zeroTest m,Form.eq,Str.atomic,
    set_self,set_other (by decide : 0 ≠ 2)]
  rfl

theorem sat_raw (m : Outside) (U : Bool → m.D → Prop) (i b : Bool) (σ : Val m.D) :
    Aux.sat m.M U σ (raw i b) ↔ Next m b (U i) (σ 0) := by
  simp only [QNames.raw,Aux.sat_ex,Aux.sat_conj,Aux.sat,Aux.sat_embed,
    sat_digit m,set_self,set_other (by decide : 0 ≠ 2)]
  rfl

theorem sat_arg (m : Outside) (U : Bool → m.D → Prop) (i b : Bool) (σ : Val m.D) (t : Nat) :
    Aux.sat m.M U σ (arg (raw i b) t) ↔ Next m b (U i) (σ t) := by
  unfold arg Logic.atVar
  split
  · next e => rw [e]; exact sat_raw m U i b σ
  · next e => simp [fol,Aux.sat,Str.atomic,Form.eq,e,sat_raw m]

omit [View] in
private theorem letter (m : Outside) (U : Bool → m.D → Prop) (i : Bool) (σ : Val m.D) (t : Nat) :
    Aux.sat m.M U σ (hole i t) ↔ U i (σ t) := Iff.rfl

theorem prove_advance (z b : Bool) : Derive (advance z b) := by
  refine complete_aux ⟨cert_wf _ (fun _ => trivial),cert_wf _ (arg_wf (raw_wf ..))⟩ ?_
  intro m U σ
  rw [advance,Aux.sat,sat_cert m U _ σ (letter m U false),
    sat_cert m U _ σ (sat_arg m U false b)]
  exact fun h => state_next h b

theorem prove_opposite (z : Bool) : Derive (opposite z) := by
  refine complete_aux ⟨cert_wf _ (fun _ => trivial),cert_wf _ (fun _ => trivial),trivial,trivial⟩ ?_
  intro m U σ
  rw [opposite,Aux.sat,sat_cert m U _ σ (letter m U false),Aux.sat,
    sat_cert m U _ σ (letter m U true),differing,sat_apart m U σ (letter m U false)
    (letter m U true)]
  intro p q a ha hb
  have he := (p.2 a ha).2.1.symm.trans (q.2 a hb).2.1
  cases z <;> simp at he

theorem prove_last {b c : Bool} (hbc : b ≠ c) : Derive (unequal b c) := by
  refine complete_aux ⟨arg_wf (raw_wf ..) _,arg_wf (raw_wf ..) _⟩ ?_
  intro m U σ
  rw [unequal,sat_apart m U σ (sat_arg m U false b) (sat_arg m U true c)]
  rintro a ⟨x,d,_⟩ ⟨y,e,_⟩
  exact hbc (digit_injective d e).2

theorem prove_equal (b : Bool) : Derive (imp differing (unequal b b)) := by
  refine complete_aux ⟨⟨trivial,trivial⟩,arg_wf (raw_wf ..) _,arg_wf (raw_wf ..) _⟩ ?_
  intro m U σ
  rw [Aux.sat,differing,sat_apart m U σ (letter m U false) (letter m U true),
    unequal,sat_apart m U σ (sat_arg m U false b) (sat_arg m U true b)]
  rintro h a ⟨x,d,p⟩ ⟨y,e,q⟩
  exact h x p ((digit_injective d e).1.symm ▸ q)


end

section
private theorem cert_subst (W : List Nat) (z : Bool) (A : QNames.Family) :
    (cert z A).subst (SIT.pass W 0) =
      cert z (fun i => (A i).subst (SIT.pass W 0)) := by
  cases z <;> simp [cert,zeroTest,conj,ex,Form.eq,subst]

private theorem cert_subst_arg (W : List Nat) (z : Bool) (A : F) :
    (cert z (arg A)).subst (SIT.pass W 0) =
      cert z (arg (A.subst (SIT.pass W 0))) := by
  rw [cert_subst]
  rfl

private theorem cert_inner (z : Bool) (g : Bool → QNames.Family) :
    (cert z (hole false)).subst g = cert z (g false) := by
  cases z <;> simp [cert,zeroTest,conj,ex,Form.eq,subst]

variable {l : List Fm}

private theorem cert_rewrap {W : List Nat} (hw : 0 ∉ W) (z b : Bool) :
    FragCalc.Stable Blocks.noInd (l ++ Blocks.base) (imp (cert (z && !b) (arg ((raw false b).subst (SIT.pass W 0))))
      (advanced W z b)) := by
  have h := FragCalc.Stable.rewrap_context (ι := Blocks.noInd) (b := (l ++ Blocks.base)) (W := W) 0 (cert (z && !b) (hole false))
    (cert_wf _ (fun _ => trivial)) (fun _ => raw false b) (fun _ => raw_wf _ _)
    (fun _ x hx => raw_fresh (fun e => hw (e ▸ hx)) _ _)
  rw [cert_inner,cert_inner] at h
  exact (FragCalc.Stable.modal Blocks.noInd (l ++ Blocks.base) Bool).eqv_fwd h

private theorem apart_rewrap {W : List Nat} (hw : 0 ∉ W) (b c : Bool) :
    FragCalc.Stable Blocks.noInd (l ++ Blocks.base) (imp ((unequal b c).subst (SIT.pass W 0)) (disjoint W b c)) := by
  have h := FragCalc.Stable.rewrap_context (ι := Blocks.noInd) (b := (l ++ Blocks.base)) (W := W) 0 differing
    ⟨trivial,trivial⟩ (fun i => raw i (if i then c else b)) (fun _ => raw_wf _ _)
    (fun _ x hx => raw_fresh (fun e => hw (e ▸ hx)) _ _)
  exact (FragCalc.Stable.modal Blocks.noInd (l ++ Blocks.base) Bool).eqv_fwd h

theorem advance_stable (z b : Bool) :
    ∃ xs : List Nat, ∀ W, 0 ∉ W → (∀ i ∈ xs, i ≠ 0 → i ∈ W) →
      UniformProof (imp (certified W false z) (advanced W z b)) := by
  obtain ⟨xs,h⟩ := Derive.template (prove_advance z b) 0
  refine ⟨xs,?_⟩
  intro W hW hxs
  obtain ⟨l,k,g⟩ := h W hxs
  rw [advance,subst,cert_subst_arg,cert_subst] at g
  refine ⟨l,k,?_⟩
  exact (FragCalc.Stable.core Blocks.noInd (l ++ Blocks.base) Bool).chain g (cert_rewrap hW z b)

theorem opposite_stable (z : Bool) :
    ∃ xs : List Nat, ∀ W, 0 ∉ W → (∀ i ∈ xs, i ≠ 0 → i ∈ W) →
      UniformProof (imp (certified W false z) (imp (certified W true (!z)) (different W))) := by
  obtain ⟨xs,h⟩ := Derive.template (prove_opposite z) 0
  refine ⟨xs,?_⟩
  intro W _ hxs
  obtain ⟨l,k,g⟩ := h W hxs
  rw [opposite,subst,subst,cert_subst,cert_subst] at g
  exact ⟨l,k,g⟩

theorem last_stable {b c : Bool} (hbc : b ≠ c) :
    ∃ xs : List Nat, ∀ W, 0 ∉ W → (∀ i ∈ xs, i ≠ 0 → i ∈ W) →
      UniformProof (disjoint W b c) := by
  obtain ⟨xs,h⟩ := Derive.template (prove_last hbc) 0
  refine ⟨xs,?_⟩
  intro W hw hxs
  obtain ⟨l,k,g⟩ := h W hxs
  exact ⟨l,k,(apart_rewrap hw b c).mp g⟩

theorem equal_stable (b : Bool) :
    ∃ xs : List Nat, ∀ W, 0 ∉ W → (∀ i ∈ xs, i ≠ 0 → i ∈ W) →
      UniformProof (imp (different W) (disjoint W b b)) := by
  obtain ⟨xs,h⟩ := Derive.template (prove_equal b) 0
  refine ⟨xs,?_⟩
  intro W hw hxs
  obtain ⟨l,k,g⟩ := h W hxs
  exact ⟨l,k,(FragCalc.Stable.core Blocks.noInd (l ++ Blocks.base) Bool).chain g (apart_rewrap hw b b)⟩

private def Ready (A : List Nat → Prop) :=
  ∃ xs : List Nat, ∀ W, 0 ∉ W → (∀ i ∈ xs, i ≠ 0 → i ∈ W) → A W

omit [View] in
private theorem Ready.and {A B : List Nat → Prop} (ha : Ready A) (hb : Ready B) :
    Ready (fun W => A W ∧ B W) := by
  obtain ⟨xs,f⟩ := ha
  obtain ⟨ys,g⟩ := hb
  exact ⟨xs ++ ys,fun W hW h =>
    ⟨f W hW (fun i hi => h i (List.mem_append_left _ hi)),
     g W hW (fun i hi => h i (List.mem_append_right _ hi))⟩⟩

omit [View] in
private theorem Ready.both {A : List Nat → Bool → Prop}
    (h : ∀ b, Ready (fun W => A W b)) : Ready (fun W => ∀ b, A W b) := by
  obtain ⟨xs,f⟩ := (h false).and (h true)
  refine ⟨xs,?_⟩
  intro W hW hs b
  cases b
  · exact (f W hW hs).1
  · exact (f W hW hs).2

theorem library :
    ∃ xs : List Nat, ∀ W, 0 ∉ W → (∀ i ∈ xs, i ≠ 0 → i ∈ W) → Library W := by
  change Ready (Library)
  unfold Library
  refine Ready.and ?_ (Ready.and ?_ (Ready.and ?_ ?_))
  · apply Ready.both
    intro z
    exact Ready.both (advance_stable z)
  · exact Ready.both opposite_stable
  · apply Ready.both
    intro b
    apply Ready.both
    intro c
    by_cases h : b = c
    · exact ⟨[],fun _ _ _ e => (e h).elim⟩
    obtain ⟨xs,g⟩ := last_stable h
    exact ⟨xs,fun W hW hs _ => g W hW hs⟩
  · exact Ready.both equal_stable


end

variable {W : List Nat}

theorem initial_proof (hW : 0 ∉ W) : Source (initial W) := by
  have hw : (QNames.base W).WF := wrap_wf W (Numeral.wf ..)
  refine (equivalent (A := initial W) ⟨hw,hw,name_wf,Numeral.wf ..,⟨trivial,hw⟩,trivial⟩).mpr ?_
  intro m σ
  have hs (τ : Val m.D) : m.M.sat τ (QNames.base W) ↔ τ 0 = m.v (m.J.R.emb 17) :=
    sat_wrap (m := m) hW (fun ρ => m.num_iff ρ 0 17) τ
  change m.M.sat σ (initial W)
  simp only [initial,Str.sat_conj,Str.sat_ex,Str.sat,hs,
    sat_arg2 (m := m) hs,sat_name m,
    m.num_iff,set_self,set_other (by decide : 0 ≠ 2),Form.eq,Str.atomic]
  exact ⟨⟨_,rfl⟩,fun a e => ⟨e.symm ▸ (show IsName m (m.v (m.J.R.emb 17)) from
    name_standard m 0),e,fun d f => e.trans f.symm⟩⟩

theorem sat_desc (m : Outside) {W : List Nat} (hW : 0 ∉ W) (g : Names.Graph) (σ : Val m.D) :
    m.M.sat σ (desc W g) ↔ σ 0 = m.v (m.J.R.emb (Words.pack (Words.varWord g.index))) := by
  induction g generalizing σ with
  | zero =>
    rw [desc,QNames.base]
    exact sat_wrap (m := m) hW (fun σ => m.num_iff σ 0 17) σ
  | digit b g ih =>
    rw [desc,step]
    apply sat_wrap (m := m) hW
    intro τ
    simp only [Str.sat_ex,Str.sat_conj,sat_arg2 (m := m) ih,sat_digit m,
      set_self,set_other (by decide : 0 ≠ 2),exists_eq_right]
    have h := digit_standard m b g.index
    exact ⟨fun d => digit_unique d h,fun e => e.symm ▸ h⟩

theorem literal_provable (hw : 0 ∉ W) (i : Nat) :
    Source (literalStatement W i) := by
  refine (equivalent (A := literalStatement W i) ⟨desc_wf _ _,Numeral.wf ..⟩).mpr ?_
  intro m σ
  simp only [literalStatement,Str.sat,sat_desc m hw,Names.index_encode,m.num_iff]
  exact fun _ h => h




end SIT.Sharp.Recast.NameProof

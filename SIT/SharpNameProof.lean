import SIT.SharpNameIndex
import SIT.FragCalcNameLiteral

/-!
# Fixed name proofs for the zero-level Hilbert theory

The positive-level template proof in FragCalcName uses positivity only
to acquire the word laws of a relational model. At level zero use the
word laws from its MSP expansion. The conclusions below use exactly the
same certificate, comparison and literal formulas. Auxiliary symbols
are introduced for the fixed logical derivations only.
-/
namespace SIT.Sharp.NameProof
open FragModal Semantics RingOps.Word Form Numeral FragName FragName.Templates

theorem laws (m : Model T0) : FragWord.Laws m.M := by
  obtain ⟨O,h,e,l⟩ := World.expands m
  rw [← e]
  exact World.ind ⟨_,O,h,l⟩

section
theorem sat_name (m : Model T0) (σ : Val m.D) :
    m.M.sat σ name ↔ IsName m (σ 0) := by
  simp only [name, Str.sat_ex,sat_rawAt m _ _ (by decide : 0 ≠ 7),set_self,
    set_other (by decide : 0 ≠ 3)]
  constructor
  · rintro ⟨r,hr,e⟩
    have hv := FragWord.Word.mkName_name (laws m) r hr
    exact ⟨_,hv.code_raw.trans e,hv⟩
  · rintro ⟨x,e,hx⟩
    exact ⟨x.raw, FragWord.Word.isName.radix_raw (laws m) hx, hx.code_raw.symm.trans e⟩

theorem sat_digit (m : Model T0) (σ : Val m.D) (b : Bool) :
    m.M.sat σ (digit b) ↔ Digit m b (σ 2) (σ 0) := by
  simp [digit,Str.sat_ex,Str.sat_conj,sat_rawAt m _ _ (by decide : 2 ≠ 7),
    Str.sat,Str.atomic,Semantics.set,m.R.toStandard.num_iff,m.R.mul_iff]
  have factor (x : m.R.Word) (hx : x.isName) :
      m.R.mulFn x.raw (m.R.emb (if b then 16 else 1)) = x.nameFactor b := by
    cases b
    · exact m.R.mul_one _
    · exact hx
  constructor
  · rintro ⟨r,⟨hr,e⟩,eq⟩
    let x := FragWord.Word.mkName (laws m) r hr
    have hx : x.isName := rfl
    have ex : x.code = σ 2 := hx.code_raw.trans e
    obtain ⟨z,hz⟩ := FragWord.Word.digitName.total (laws m) hx b
    refine ⟨x,ex,z,?_,hz⟩
    rw [hz.code,← factor x hx,ex]
    exact eq
  · rintro ⟨x,e,z,g,hz⟩
    refine ⟨x.raw,⟨FragWord.Word.isName.radix_raw (laws m) hz.1,hz.1.code_raw.symm.trans e⟩,?_⟩
    rw [factor x hz.1,← e,← hz.code,g]

variable {m : Model T0} {a d v t : m.D} {b c : Bool}

theorem isName_code (x : m.R.Word) : IsName m x.code ↔ x.isName := by
  constructor
  · rintro ⟨y,e,h⟩
    exact (FragWord.Word.code_inj (laws m) e) ▸ h
  · intro h
    exact ⟨x,rfl,h⟩

theorem digit_code (x z : m.R.Word) : Digit m b x.code z.code ↔ digitName b x z := by
  constructor
  · rintro ⟨y,e,u,f,h⟩
    rw [FragWord.Word.code_inj (laws m) e,FragWord.Word.code_inj (laws m) f] at h
    exact h
  · intro h
    exact ⟨x,rfl,z,rfl,h⟩

theorem name_total (ha : IsName m a) (b : Bool) : ∃ d, Digit m b a d := by
  obtain ⟨x,rfl,hx⟩ := ha
  obtain ⟨z,hz⟩ := FragWord.Word.digitName.total (laws m) hx b
  exact ⟨z.code,(digit_code x z).mpr hz⟩

theorem digit_unique (h : Digit m b a d) (k : Digit m b a t) : d = t := by
  obtain ⟨x,rfl,z,rfl,hz⟩ := h
  obtain ⟨y,ey,u,rfl,hu⟩ := k
  rw [FragWord.Word.code_inj (laws m) ey] at hu
  rw [hz.unique hu]

theorem digit_injective (h : Digit m b a d) (k : Digit m c v d) : a = v ∧ b = c := by
  obtain ⟨x,rfl,z,rfl,hz⟩ := h
  obtain ⟨y,rfl,u,eu,hu⟩ := k
  rw [FragWord.Word.code_inj (laws m) eu] at hu
  obtain ⟨e,f⟩ := FragWord.Word.digitName.injective (laws m) hz hu
  exact ⟨congrArg code e,f⟩

theorem digit_standard (m : Model T0) (b : Bool) (i : Nat) :
    Digit m b (m.R.emb (Words.pack (Words.varWord i)))
      (m.R.emb (Words.pack (Words.varWord (2*i+b.toNat)))) := by
  rw [← m.R.word_code,← m.R.word_code,digit_code]
  exact FragWord.Word.digitName.standard (laws m) m.R b i

theorem name_standard (m : Model T0) (i : Nat) :
    IsName m (m.R.emb (Words.pack (Words.varWord i))) := by
  rw [← m.R.word_code,isName_code]
  exact FragWord.Word.var_name (laws m) m.R i


end

section
variable {m : Model T0} {b c z : Bool} {p q : m.D → Prop}

theorem state_next (h : State m z p) (b : Bool) :
    State m (z && !b) (Next m b p) := by
  obtain ⟨a,ha⟩ := h.1
  obtain ⟨y,hy⟩ := name_total (h.2 a ha).1 b
  refine ⟨⟨y,a,hy,ha⟩,?_⟩
  rintro x ⟨u,d,hu⟩
  obtain ⟨_,hz,hf⟩ := h.2 u hu
  refine ⟨d.typed,?_,?_⟩
  · have d0 : Digit m false (m.R.emb 17) (m.R.emb 17) := digit_standard m false 0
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

theorem sat_cert (m : Model T0) (U : Bool → m.D → Prop) (z : Bool) (σ : Val m.D)
    {p : m.D → Prop} {A : Templates.Family} (ha : ∀ σ j, Aux.sat m.M U σ (A j) ↔ p (σ j)) :
    Aux.sat m.M U σ (cert z A) ↔ State m z p := by
  simp only [cert,Aux.sat_conj,Aux.sat_ex,Aux.sat,Aux.sat_embed,
    ha,sat_name m,sat_zeroTest m,Form.eq,Str.atomic,
    set_self,set_other (by decide : 0 ≠ 2)]
  rfl

theorem sat_raw (m : Model T0) (U : Bool → m.D → Prop) (i b : Bool) (σ : Val m.D) :
    Aux.sat m.M U σ (raw i b) ↔ Next m b (U i) (σ 0) := by
  simp only [Templates.raw,Aux.sat_ex,Aux.sat_conj,Aux.sat,Aux.sat_embed,
    sat_digit m,set_self,set_other (by decide : 0 ≠ 2)]
  rfl

theorem sat_arg (m : Model T0) (U : Bool → m.D → Prop) (i b : Bool) (σ : Val m.D) (t : Nat) :
    Aux.sat m.M U σ (arg (raw i b) t) ↔ Next m b (U i) (σ t) := by
  unfold arg Logic.atVar
  split
  · next e => rw [e]; exact sat_raw m U i b σ
  · next e => simp [fol,Aux.sat,Str.atomic,Form.eq,e,sat_raw m]

private theorem letter (m : Model T0) (U : Bool → m.D → Prop) (i : Bool) (σ : Val m.D) (t : Nat) :
    Aux.sat m.M U σ (hole i t) ↔ U i (σ t) := Iff.rfl

private theorem prove {A : F} (hw : A.WF)
    (h : ∀ (m : Model T0) (U : Bool → m.D → Prop) (σ : Val m.D), Aux.sat m.M U σ A) :
    FragCalc.Provable T0.allowed T0.axioms A := by
  refine FragCalc.complete_aux T0.wf hw ?_
  intro D nd M hb hi
  exact h (Model.ofModels M hb hi)

theorem prove_advance (z b : Bool) : FragCalc.Provable T0.allowed T0.axioms (advance z b) := by
  refine prove ⟨cert_wf _ (fun _ => trivial),cert_wf _ (arg_wf (raw_wf ..))⟩ ?_
  intro m U σ
  rw [advance,Aux.sat,sat_cert m U _ σ (letter m U false),
    sat_cert m U _ σ (sat_arg m U false b)]
  exact fun h => state_next h b

theorem prove_opposite (z : Bool) : FragCalc.Provable T0.allowed T0.axioms (opposite z) := by
  refine prove ⟨cert_wf _ (fun _ => trivial),cert_wf _ (fun _ => trivial),trivial,trivial⟩ ?_
  intro m U σ
  rw [opposite,Aux.sat,sat_cert m U _ σ (letter m U false),Aux.sat,
    sat_cert m U _ σ (letter m U true),differing,sat_apart m U σ (letter m U false)
    (letter m U true)]
  intro p q a ha hb
  have he := (p.2 a ha).2.1.symm.trans (q.2 a hb).2.1
  cases z <;> simp at he

theorem prove_last {b c : Bool} (hbc : b ≠ c) : FragCalc.Provable T0.allowed T0.axioms (unequal b c) := by
  refine prove ⟨arg_wf (raw_wf ..) _,arg_wf (raw_wf ..) _⟩ ?_
  intro m U σ
  rw [unequal,sat_apart m U σ (sat_arg m U false b) (sat_arg m U true c)]
  rintro a ⟨x,d,_⟩ ⟨y,e,_⟩
  exact hbc (digit_injective d e).2

theorem prove_equal (b : Bool) : FragCalc.Provable T0.allowed T0.axioms (imp differing (unequal b b)) := by
  refine prove ⟨⟨trivial,trivial⟩,arg_wf (raw_wf ..) _,arg_wf (raw_wf ..) _⟩ ?_
  intro m U σ
  rw [Aux.sat,differing,sat_apart m U σ (letter m U false) (letter m U true),
    unequal,sat_apart m U σ (sat_arg m U false b) (sat_arg m U true b)]
  rintro h a ⟨x,d,p⟩ ⟨y,e,q⟩
  exact h x p ((digit_injective d e).1.symm ▸ q)


end

section
private theorem cert_subst (W : List Nat) (z : Bool) (A : Templates.Family) :
    (cert z A).subst (pass W 0) =
      cert z (fun i => (A i).subst (pass W 0)) := by
  cases z <;> simp [cert,zeroTest,conj,ex,Form.eq,subst]

private theorem cert_subst_arg (W : List Nat) (z : Bool) (A : F) :
    (cert z (arg A)).subst (pass W 0) =
      cert z (arg (A.subst (pass W 0))) := by
  rw [cert_subst]
  rfl

private theorem cert_inner (z : Bool) (g : Bool → Templates.Family) :
    (cert z (hole false)).subst g = cert z (g false) := by
  cases z <;> simp [cert,zeroTest,conj,ex,Form.eq,subst]

private theorem cert_rewrap {W : List Nat} (hw : 0 ∉ W) (z b : Bool) :
    FragCalc.Stable T0.allowed T0.axioms (imp (cert (z && !b) (arg ((raw false b).subst (pass W 0))))
      (advanced W z b)) := by
  have h := FragCalc.Stable.rewrap_context (ι := T0.allowed) (b := T0.axioms) (W := W) 0 (cert (z && !b) (hole false))
    (cert_wf _ (fun _ => trivial)) (fun _ => raw false b) (fun _ => raw_wf _ _)
    (fun _ x hx => raw_fresh (fun e => hw (e ▸ hx)) _ _)
  rw [cert_inner,cert_inner] at h
  exact (FragCalc.Stable.modal T0.allowed T0.axioms Bool).eqv_fwd h

private theorem apart_rewrap {W : List Nat} (hw : 0 ∉ W) (b c : Bool) :
    FragCalc.Stable T0.allowed T0.axioms (imp ((unequal b c).subst (pass W 0)) (disjoint W b c)) := by
  have h := FragCalc.Stable.rewrap_context (ι := T0.allowed) (b := T0.axioms) (W := W) 0 differing
    ⟨trivial,trivial⟩ (fun i => raw i (if i then c else b)) (fun _ => raw_wf _ _)
    (fun _ x hx => raw_fresh (fun e => hw (e ▸ hx)) _ _)
  exact (FragCalc.Stable.modal T0.allowed T0.axioms Bool).eqv_fwd h

theorem advance_stable (z b : Bool) :
    ∃ xs : List Nat, ∀ W, 0 ∉ W → (∀ i ∈ xs, i ≠ 0 → i ∈ W) →
      FragCalc.Stable T0.allowed T0.axioms (imp (certified W false z) (advanced W z b)) := by
  obtain ⟨xs,h⟩ := FragCalc.stable_template (prove_advance z b) 0
  refine ⟨xs,?_⟩
  intro W hW hxs
  have g := h W hxs
  rw [advance,subst,cert_subst_arg,cert_subst] at g
  exact (FragCalc.Stable.core T0.allowed T0.axioms Bool).chain g (cert_rewrap hW z b)

theorem opposite_stable (z : Bool) :
    ∃ xs : List Nat, ∀ W, 0 ∉ W → (∀ i ∈ xs, i ≠ 0 → i ∈ W) →
      FragCalc.Stable T0.allowed T0.axioms (imp (certified W false z) (imp (certified W true (!z)) (different W))) := by
  obtain ⟨xs,h⟩ := FragCalc.stable_template (prove_opposite z) 0
  refine ⟨xs,?_⟩
  intro W _ hxs
  have g := h W hxs
  rw [opposite,subst,subst,cert_subst,cert_subst] at g
  exact g

theorem last_stable {b c : Bool} (hbc : b ≠ c) :
    ∃ xs : List Nat, ∀ W, 0 ∉ W → (∀ i ∈ xs, i ≠ 0 → i ∈ W) →
      FragCalc.Stable T0.allowed T0.axioms (disjoint W b c) := by
  obtain ⟨xs,h⟩ := FragCalc.stable_template (prove_last hbc) 0
  exact ⟨xs,fun W hw hxs => (apart_rewrap hw b c).mp (h W hxs)⟩

theorem equal_stable (b : Bool) :
    ∃ xs : List Nat, ∀ W, 0 ∉ W → (∀ i ∈ xs, i ≠ 0 → i ∈ W) →
      FragCalc.Stable T0.allowed T0.axioms (imp (different W) (disjoint W b b)) := by
  obtain ⟨xs,h⟩ := FragCalc.stable_template (prove_equal b) 0
  exact ⟨xs,fun W hw hxs => (FragCalc.Stable.core T0.allowed T0.axioms Bool).chain (h W hxs) (apart_rewrap hw b b)⟩

private def Ready (A : List Nat → Prop) :=
  ∃ xs : List Nat, ∀ W, 0 ∉ W → (∀ i ∈ xs, i ≠ 0 → i ∈ W) → A W

private theorem Ready.and {A B : List Nat → Prop} (ha : Ready A) (hb : Ready B) :
    Ready (fun W => A W ∧ B W) := by
  obtain ⟨xs,f⟩ := ha
  obtain ⟨ys,g⟩ := hb
  exact ⟨xs ++ ys,fun W hW h =>
    ⟨f W hW (fun i hi => h i (List.mem_append_left _ hi)),
     g W hW (fun i hi => h i (List.mem_append_right _ hi))⟩⟩

private theorem Ready.both {A : List Nat → Bool → Prop}
    (h : ∀ b, Ready (fun W => A W b)) : Ready (fun W => ∀ b, A W b) := by
  obtain ⟨xs,f⟩ := (h false).and (h true)
  refine ⟨xs,?_⟩
  intro W hW hs b
  cases b
  · exact (f W hW hs).1
  · exact (f W hW hs).2

theorem library :
    ∃ xs : List Nat, ∀ W, 0 ∉ W → (∀ i ∈ xs, i ≠ 0 → i ∈ W) → Library T0 W := by
  change Ready (Library T0)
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

theorem initial_proof (hW : 0 ∉ W) : T0.Proves (initial W) := by
  have hw : (Templates.base W).WF := wrap_wf W (Numeral.wf ..)
  refine FragCalc.complete T0.wf ⟨hw,hw,name_wf,Numeral.wf ..,⟨trivial,hw⟩,trivial⟩ ?_
  intro D nd M hb hi σ
  let m : Model T0 := Model.ofModels M hb hi
  have hs (τ : Val m.D) : m.M.sat τ (Templates.base W) ↔ τ 0 = m.R.emb 17 :=
    sat_wrap (m := m) hW (fun ρ => m.R.toStandard.num_iff ρ 0 17) τ
  change m.M.sat σ (initial W)
  simp only [initial,Str.sat_conj,Str.sat_ex,Str.sat,hs,
    sat_arg2 (m := m) hs,sat_name m,
    m.R.toStandard.num_iff,set_self,set_other (by decide : 0 ≠ 2),Form.eq,Str.atomic]
  exact ⟨⟨_,rfl⟩,fun a e => ⟨e.symm ▸ (show IsName m (m.R.emb 17) from
    name_standard m 0),e,fun d f => e.trans f.symm⟩⟩

theorem sat_desc (m : Model T0) {W : List Nat} (hW : 0 ∉ W) (g : Names.Graph) (σ : Val m.D) :
    m.M.sat σ (desc W g) ↔ σ 0 = m.R.emb (Words.pack (Words.varWord g.index)) := by
  induction g generalizing σ with
  | zero =>
    rw [desc,Templates.base]
    exact sat_wrap (m := m) hW (fun σ => m.R.toStandard.num_iff σ 0 17) σ
  | digit b g ih =>
    rw [desc,step]
    apply sat_wrap (m := m) hW
    intro τ
    simp only [Str.sat_ex,Str.sat_conj,sat_arg2 (m := m) ih,sat_digit m,
      set_self,set_other (by decide : 0 ≠ 2),exists_eq_right]
    have h := digit_standard m b g.index
    exact ⟨fun d => digit_unique d h,fun e => e.symm ▸ h⟩

theorem literal_provable (hw : 0 ∉ W) (i : Nat) :
    T0.Proves (literalStatement W i) := by
  refine (proves_iff (A := literalStatement W i) T0 ⟨desc_wf _ _,Numeral.wf ..⟩).mpr ?_
  intro m σ
  simp only [literalStatement,Str.sat,sat_desc m hw,Names.index_encode,m.R.toStandard.num_iff]
  exact fun _ h => h



end SIT.Sharp.NameProof

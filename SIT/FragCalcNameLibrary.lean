import SIT.FragCalcNameBuild

/-!
# One finite library for all digits, flags and comparisons

Completeness yields the initial fixed proof. Stable templates handle
the four combinations of input flags and the four pairs of final bits.
A single size exponent is fixed before the model and the name words.
-/
namespace SIT.FragName.Templates
open Form Semantics RingOps FragModal FragModal.Model FragModal.Replay
open FragCheck.Pattern FragCheck.Pattern.Printed FragCalc.Stable Words

variable {T : Theory} {m : Model T} {g : Syntax m} (hp : T.Positive)
    {v w a b x y : m.R.Word} {n u : m.D} {W : List Nat}

def atArg (A : Fm) (i : Nat) := (fol Empty).atVar 0 A i
def wrapped (W : List Nat) (A : Fm) := (fol Empty).prefix W A
def base (W : List Nat) := wrapped W initialBody

theorem base_word (W : List Nat) :
    wrap hp W (m.R.word (word initialBody)) = m.R.word (word (base W)) := by
  have he : word (base W) = headers W ++ word initialBody := by
    induction W with
    | nil => rfl
    | cons i is ih =>
      change word (all i (base is)) = _
      simp [Words.word,ih,headers,List.append_assoc]
  rw [he,literal_append hp];rfl

theorem wrap_wf (W : List Nat) {A : Fm} (ha : A.WF) : (wrapped W A).WF := by
  induction W with
  | nil => exact ha
  | cons _ _ ih => exact ih

theorem sat_wrap {W : List Nat} (hW : 0 ∉ W) {A : Fm} {m : Model T} {v : m.D}
    (h : ∀ σ, m.M.sat σ A ↔ σ 0 = v) (σ : Val m.D) :
    m.M.sat σ (wrapped W A) ↔ σ 0 = v := by
  induction W generalizing σ with
  | nil => exact h σ
  | cons i is ih =>
    simp only [List.mem_cons,not_or] at hW
    change m.M.sat σ (all i (wrapped is A)) ↔ _
    rw [Str.sat]
    simp only [ih hW.2,set_other hW.1]
    exact ⟨fun h' => h' v,fun e _ => e⟩

theorem sat_arg2 {A : Fm} {m : Model T} {v : m.D}
    (h : ∀ σ, m.M.sat σ A ↔ σ 0 = v) (σ : Val m.D) :
    m.M.sat σ (atArg A 2) ↔ σ 2 = v := by
  change m.M.sat σ (all 0 (imp (Form.eq 0 2) A)) ↔ _
  simp [Str.sat,Form.eq,Str.atomic,h]

noncomputable def initial (W : List Nat) : Fm :=
  let A := base W
  conj (ex 0 A) (all 0 (imp A (conj (name)
    (conj (Numeral.num 0 17) (all 2 (imp (atArg A 2) (Form.eq 0 2)))))))

include hp in
theorem initial_proof (hW : 0 ∉ W) : T.Proves (initial W) := by
  have hw : (base W).WF := wrap_wf W (Numeral.wf ..)
  refine FragCalc.complete T.wf ⟨hw,hw,name_wf,Numeral.wf ..,⟨trivial,hw⟩,trivial⟩ ?_
  intro D nd M hb hi σ
  let m : Model T := Model.ofModels M hb hi
  have hs (τ : Val m.D) : m.M.sat τ (base W) ↔ τ 0 = m.R.emb 17 :=
    sat_wrap (m := m) hW (fun ρ => m.R.toStandard.num_iff ρ 0 17) τ
  change m.M.sat σ (initial W)
  simp only [initial,Str.sat_conj,Str.sat_ex,Str.sat,hs,
    sat_arg2 (m := m) hs,sat_name hp m,
    m.R.toStandard.num_iff,set_self,set_other (by decide : 0 ≠ 2),Form.eq,Str.atomic]
  exact ⟨⟨_,rfl⟩,fun a e => ⟨e.symm ▸ (show IsName m (m.R.emb 17) from
    IsName.standard hp m 0),e,fun d f => e.trans f.symm⟩⟩

local infixr:70 " ⋄ " => FragWord.Word.cat (m.weak hp)

theorem initial_word (W : List Nat) :
    line hp true (m.R.word (Words.word (base W))) =
      m.R.word (Words.word (initial W)) := by
  have cons (d : Words.Tok) (A : Fm) :
      m.R.word (d :: Words.word A) = m.R.word [d] ⋄ m.R.word (Words.word A) := literal_cons hp .. 
  have neg (A : Fm) : m.R.word (Words.word A.neg) =
      m.R.word [.neg] ⋄ m.R.word (Words.word A) := cons .. 
  have all (i : Nat) (A : Fm) : m.R.word (Words.word (A.all i)) =
      m.R.word [.all] ⋄ m.R.word (Words.varWord i) ⋄ m.R.word (Words.word A) := by
    rw [Words.word,literal_cons hp,literal_append hp]
  have imp (A B : Fm) : m.R.word (Words.word (A.imp B)) =
      m.R.word [.imp] ⋄ m.R.word (Words.word A) ⋄ m.R.word (Words.word B) := by
    rw [Words.word,literal_cons hp,literal_append hp]
  simp only [line,cert,zeroTest,initial,ex,conj,arg,Logic.atVar,atArg,fol,print,
    print_embed,if_neg (by decide : 2 ≠ 0),if_true,neg,imp,all]
  rfl

def Library (T : Theory) (W : List Nat) :=
  (∀ z b, FragCalc.Stable T.allowed T.axioms (imp (certified W false z) (advanced W z b))) ∧
  (∀ z, FragCalc.Stable T.allowed T.axioms
    (imp (certified W false z) (imp (certified W true (!z)) (different W)))) ∧
  (∀ b c, b ≠ c → FragCalc.Stable T.allowed T.axioms (disjoint W b c)) ∧
  (∀ b, FragCalc.Stable T.allowed T.axioms (imp (different W) (disjoint W b b)))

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

include hp in
theorem library :
    ∃ xs : List Nat, ∀ W, 0 ∉ W → (∀ i ∈ xs, i ≠ 0 → i ∈ W) → Library T W := by
  change Ready (Library T)
  unfold Library
  refine Ready.and ?_ (Ready.and ?_ (Ready.and ?_ ?_))
  · apply Ready.both
    intro z
    exact Ready.both (advance_stable hp z)
  · exact Ready.both (opposite_stable hp)
  · apply Ready.both
    intro b
    apply Ready.both
    intro c
    by_cases h : b = c
    · exact ⟨[],fun _ _ _ e => (e h).elim⟩
    obtain ⟨xs,g⟩ := last_stable hp h
    exact ⟨xs,fun W hW hs _ => g W hW hs⟩
  · exact Ready.both (equal_stable hp)

noncomputable def stop (W : List Nat) (z : Bool) : F :=
  imp (certified W false z) (imp (certified W true (!z)) (different W))

noncomputable def branch (W : List Nat) (b c : Bool) : F :=
  if b = c then imp (different W) (disjoint W b b) else disjoint W b c

def Fixed (A : F) (k : Nat) :=
  ∀ (m : Model T) (g : Syntax m), Closed hp g →
  ∀ (u : m.D) (f : Bool → m.R.Word), m.M.le (m.R.emb 16) u →
    (∀ i, Ok hp g (f i)) → (∀ i, m.M.le (f i).scale u) →
      Proof hp g (power m.R u k) (print hp f A)

variable {hp}

theorem Fixed.mono {A : F} {k j : Nat} (h : Fixed hp A k) (e : k ≤ j) : Fixed hp A j := by
  intro m g c u f h16 hf hs
  apply (h m g c u f h16 hf hs).mono
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le e
  have h1 := m.R.trans ((m.R.le _ _).mpr (by decide : 1 ≤ 16)) h16
  have h2 := power_mono (R := m.R) h1 d
  rw [power_one] at h2
  rw [power_add]
  exact m.R.le_mul_of_pos_right _ ((m.R.pos_iff _).mpr ((m.R.one_le_iff _).mp h2))

theorem fixed_bound {A : Bool → Bool → F}
    (h : ∀ z b, FragCalc.Stable T.allowed T.axioms (A z b)) :
    ∃ k, ∀ z b, Fixed hp (A z b) k := by
  have g (z b : Bool) : ∃ k, Fixed hp (A z b) k := by
    obtain ⟨k,e⟩ := (h z b).fits hp
    exact ⟨k,fun m g c u f h16 hf => e m g c u f h16 (fun i => (hf i).1) (fun i => (hf i).2)⟩
  obtain ⟨k,hk⟩ := g false false
  obtain ⟨l,hl⟩ := g false true
  obtain ⟨p,hp⟩ := g true false
  obtain ⟨q,hq⟩ := g true true
  refine ⟨k+l+p+q,?_⟩
  intro z b
  cases z <;> cases b
  · exact hk.mono (by omega)
  · exact hl.mono (by omega)
  · exact hp.mono (by omega)
  · exact hq.mono (by omega)

theorem branch_bound (lib : Library T W) : ∃ k, ∀ b c, Fixed hp (branch W b c) k := by
  apply fixed_bound
  intro b c
  by_cases h : b = c
  · rw [branch,if_pos h]
    exact lib.2.2.2 b
  · rw [branch,if_neg h]
    exact lib.2.2.1 b c h

theorem stop_bound (lib : Library T W) : ∃ k, ∀ z, Fixed hp (stop W z) k := by
  obtain ⟨k,h⟩ := fixed_bound (hp := hp) (A := fun z _ => stop W z) (fun z _ => lib.2.1 z)
  exact ⟨k,fun z => h z false⟩

theorem Fixed.apply {A : F} {k : Nat} (h : Fixed hp A k) (c : Closed hp g)
    (hv : v.isName) (hx : Ok hp g x) (hy : Ok hp g y)
    (lx : m.M.le x.scale (power m.R v.scale (budget W)))
    (ly : m.M.le y.scale (power m.R v.scale (budget W))) :
    Proof hp g (power m.R v.scale ((budget W+1)*k))
      (print hp (fun i : Bool => if i then y else x) A) := by
  have hu := power_le_power v (show 1 ≤ budget W + 1 by omega)
  rw [power,power,m.R.one_mul] at hu
  rw [← compound]
  apply h m g c _ _ (m.R.trans hv.scale_bound hu)
  · intro i
    cases i
    · exact hx
    · exact hy
  · intro i
    cases i
    · exact m.R.trans lx (power_le_power v (Nat.le_succ _))
    · exact m.R.trans ly (power_le_power v (Nat.le_succ _))

end SIT.FragName.Templates

import SIT.FragCalcNameCert

/-!
# Comparison certificates in the first positive fragment

At equal final bits both unary names shrink. The budget uses the
product of their scales, so its bit length is linear in the sum of
their unary lengths. Unequal final bits need a single fixed template.
At zero the flag certificates of the two names suffice.
-/
namespace SIT.FragName.Templates
open Semantics RingOps FragModal FragModal.Model FragModal.Replay
open FragCheck.Pattern FragCheck.Pattern.Printed FragCalc.Stable Words
variable {T : Theory} {m : Model T} {g : Syntax m} {hp : T.Positive}
    {v w a b x y t r : m.R.Word} {W : List Nat}

local infixr:70 " ⋄ " => FragWord.Word.cat (m.weak hp)

theorem Ok.imp (c : Closed hp g) (h : Ok hp g x) (k : Ok hp g y) :
    Ok hp g (impW hp m x y) :=
  ⟨c.form_imp h.1 k.1, (m.stream hp).clean_cat
    (FragWord.token_clean m.R (m.weak hp) (by decide : Tok.imp ≠ .sep))
      ((m.stream hp).clean_cat h.2 k.2)⟩

def Compare (hp : T.Positive) (g : Syntax m) (W : List Nat) (K : Nat)
    (t r v w : m.R.Word) :=
  v = w ∨ ∀ x, (m.stream hp).lookup t v x → ∀ y, (m.stream hp).lookup r w y →
    Proof hp g (power m.R (m.R.mulFn v.scale w.scale) K)
      (apartLine hp (wrap hp W x) (wrap hp W y))

theorem pair_apply {A : F} {k : Nat} (h : Fixed hp A k) (c : Closed hp g)
    (hx : Ok hp g x) (hy : Ok hp g y) (hv : v.isName)
    (lx : m.M.le x.scale (power m.R v.scale (budget W)))
    (ly : m.M.le y.scale (power m.R w.scale (budget W))) :
    Proof hp g (power m.R (m.R.mulFn v.scale w.scale) ((budget W+1)*k))
      (print hp (fun i : Bool => if i then y else x) A) := by
  have lv := FragWord.Word.left_le_cat_scale (m.weak hp) v w
  have lw := FragWord.Word.right_le_cat_scale (m.weak hp) v w
  have hu := power_le_power (v ⋄ w) (show 1 ≤ budget W + 1 by omega)
  rw [power,power,m.R.one_mul] at hu
  rw [← compound]
  apply h m g c _ _ (m.R.trans hv.scale_bound (m.R.trans lv hu))
  · intro i
    cases i
    · exact hx
    · exact hy
  · intro i
    cases i
    · exact m.R.trans lx (m.R.trans (power_mono lv _) (power_le_power (v ⋄ w) (Nat.le_succ _)))
    · exact m.R.trans ly (m.R.trans (power_mono lw _) (power_le_power (v ⋄ w) (Nat.le_succ _)))

def stopCost (D E : Nat) := D+((D+(E+E))+(D+(E+E)))

theorem stop_step {D J : Nat} (c : Closed hp g) (stops : ∀ z, Fixed hp (stop W z) J)
    (left : Trace hp g W t) (right : Trace hp g W r)
    (hx : (m.stream hp).lookup t v x) (hy : (m.stream hp).lookup r w y)
    {z : Bool}
    (px : Proof hp g (power m.R v.scale D) (line hp z (wrap hp W x)))
    (py : Proof hp g (power m.R w.scale D) (line hp (!z) (wrap hp W y))) :
    Proof hp g (power m.R (m.R.mulFn v.scale w.scale) (stopCost D ((budget W+1)*J)))
      (apartLine hp (wrap hp W x) (wrap hp W y)) := by
  obtain ⟨hv,ox,lx,_⟩ := left.out hx
  obtain ⟨_,oy,ly,_⟩ := right.out hy
  have h := pair_apply (stops z) c ox oy hv lx ly
  rw [stop,print,print,certified,certified,different,print_apart hp,print_line,print_line,
    print_prev hp,print_prev hp] at h
  have p : Proof hp g (power m.R (m.R.mulFn v.scale w.scale) D) _ := px.mono (power_mono (FragWord.Word.left_le_cat_scale (m.weak hp) v w) _)
  have q : Proof hp g (power m.R (m.R.mulFn v.scale w.scale) D) _ := py.mono (power_mono (FragWord.Word.right_le_cat_scale (m.weak hp) v w) _)
  have ok := (ox.wrap c W).apart c (oy.wrap c W)
  have d := (Proof.mp (Proof.mp h p (((oy.wrap c W).line c (!z)).imp c ok)) q ok)
  simp only [← power_add] at d
  exact d

theorem pair_pay {C : Nat} {d : Bool} (hd : Word.digitName d a v)
    (he : Word.digitName d b w) (ne : v ≠ m.R.word [.v]) (nf : w ≠ m.R.word [.v])
    (step : Proof hp g (power m.R (m.R.mulFn v.scale w.scale) C) (impW hp m x y))
    (prev : Proof hp g (power m.R (m.R.mulFn a.scale b.scale) (3*(C+C))) x)
    (ok : Ok hp g y) : Proof hp g (power m.R (m.R.mulFn v.scale w.scale) (3*(C+C))) y := by
  apply (step.mp prev ok).mono
  rw [← power_add]
  have bound : m.M.le (power m.R (m.R.mulFn a.scale b.scale) (3*(C+C)))
      (power m.R (m.R.mulFn v.scale w.scale) (2*(C+C))) := by
    rw [power_mul_dist,power_mul_dist]
    exact m.R.mul_le_mul (shrink (hp := hp) hd ne _) (shrink (hp := hp) he nf _)
  have eq : 3*(C+C) = 2*(C+C)+(C+C) := by omega
  rw [eq,power_add m.R (m.R.mulFn v.scale w.scale) (2*(C+C))]
  rw [eq] at bound
  exact m.R.mul_le_mul_right _ bound

theorem compare_step {D J K C : Nat}
    (c : Closed hp g) (left : Trace hp g W t) (right : Trace hp g W r)
    (stops : ∀ z, Fixed hp (stop W z) J) (steps : ∀ b d, Fixed hp (branch W b d) K)
    (lJ : stopCost D ((budget W+1)*J) ≤ C) (lK : (budget W+1)*K ≤ C)
    (px : Single hp g W D t v) (py : Single hp g W D r w)
    (ih : ∀ a b, a.isName → b.isName → m.R.LT a.scale v.scale → m.R.LT b.scale w.scale →
      Compare hp g W (3*(C+C)) t r a b) :
    Compare hp g W (3*(C+C)) t r v w := by
  by_cases eq : v = w
  · exact Or.inl eq
  right
  intro x hx y hy
  have zero {z : Bool} (hz : IsZero v z) (hz' : IsZero w (!z)) :=
    (stop_step c stops left right hx hy (px x hx _ hz) (py y hy _ hz')).mono
      (power_le_power (v ⋄ w) (Nat.le_trans lJ (show C ≤ 3*(C+C) by omega)))
  by_cases ev : v = m.R.word [.v]
  · exact zero (z := true) (by simp [IsZero,ev]) (by simp [IsZero,← ev,Ne.symm eq])
  by_cases ew : w = m.R.word [.v]
  · exact zero (z := false) (by simp [IsZero,ev]) (by simp [IsZero,ew])
  obtain ⟨a,X,ha,i,di,ex⟩ := left.parent hx ev
  obtain ⟨b,Y,hb,j,dj,ey⟩ := right.parent hy ew
  obtain ⟨_,ox,lx,_⟩ := left.out ha
  obtain ⟨_,oy,ly,_⟩ := right.out hb
  have la := parent_scale hp di ev
  have lb := parent_scale hp dj ew
  have h := pair_apply (steps i j) c ox oy di.2.1
    (m.R.trans lx (power_mono (m.R.le_of_lt la) _))
    (m.R.trans ly (power_mono (m.R.le_of_lt lb) _))
  by_cases e : i = j
  · subst j
    have ne : a ≠ b := by
      rintro rfl
      exact eq (di.unique dj)
    have old := (ih a b di.1 dj.1 la lb).resolve_left ne X ha Y hb
    rw [branch,if_pos rfl,print,different,disjoint,print_apart hp,print_apart hp,
      print_body hp,print_body hp,print_prev hp,print_prev hp] at h
    rw [ex,ey]
    exact pair_pay di dj ev ew (h.mono (power_le_power (v ⋄ w) lK)) old
      (((ox.next c W i).wrap c W).apart c ((oy.next c W i).wrap c W))
  rw [branch,if_neg e,disjoint,print_apart hp,print_body hp,print_body hp] at h
  rw [ex,ey]
  exact h.mono (power_le_power (v ⋄ w) (Nat.le_trans lK (by omega)))

end SIT.FragName.Templates

namespace SIT.FragName.Templates
open FragDef Semantics FragModal FragModal.Replay FragBuss FragCheck.Pattern
variable {D : Type} {R : Ops D} {i : Nat} {H : R.Models i} {Γ : Ctx D}
    {T : Theory} {baseAx : R.graphs.Models T.axioms} {schemaAx : FragCalc.Induction T.allowed R.graphs}
    {pos : T.Positive} {g : Syntax (Model.ofBuss (T := T) H baseAx schemaAx)} {r t v w x y : WFn H Γ} (hi : 1 ≤ i)
    {σ : Val D} {u : Γ.X} {W : List Nat}

include hi in
theorem apart_num (hx : WNum H Γ x) (hy : WNum H Γ y) :
    WNum H Γ (fun j => apartLine (m := (Model.ofBuss (T := T) H baseAx schemaAx)) pos (x j) (y j)) := by
  apply print_num (pos := pos) (baseAx := baseAx) (schemaAx := schemaAx) (f := fun j (b : Bool) => if b then y j else x j) hi _ _
  intro b
  cases b
  · exact hx
  · exact hy

include hi in
theorem compare_sig (W : List Nat) (K : Nat) (hl : LabelSig H Γ (g.labels pos))
    (ht : WNum H Γ t) (hr : WNum H Γ r) (hv : WNum H Γ v) (hw : WNum H Γ w) :
    Sig R Γ (fun j => Compare pos g W K (t j) (r j) (v j) (w j)) := by
  unfold Compare
  refine (hv.eq hw).yes.or ?_
  apply ht.allLookup hv hi
  intro Δ ρ e x hx
  apply (hr.lift e).allLookup (hw.lift e) hi
  intro Θ s f y hy
  have both := (hv.scale.rmul H hw.scale).power H K
  exact proof_sig (pos := pos) hi (hl.lift (e.comp f)) (both.lift (e.comp f))
    (apart_num (pos := pos) (baseAx := baseAx) (schemaAx := schemaAx) hi (wrap_num (pos := pos) (baseAx := baseAx) (schemaAx := schemaAx) hi W (hx.lift f)) (wrap_num (pos := pos) (baseAx := baseAx) (schemaAx := schemaAx) hi W hy))

def Separation (pos : T.Positive) (i : Nat) (hi : 1 ≤ i) (W : List Nat) (K : Nat) :=
  ∀ {D : Type} {R : Ops D} {H : R.Models i} {Γ : Ctx D} {σ : Val D} {u : Γ.X}
      {baseAx : R.graphs.Models T.axioms} {schemaAx : FragCalc.Induction T.allowed R.graphs}
      {g : Syntax (Model.ofBuss (T := T) H baseAx schemaAx)}, Closed pos g →
      LabelSig H Γ (g.labels pos) → Γ.sat σ u →
    ∀ {t r v w x y : H.ring.Word}, Trace pos g W t → Trace pos g W r →
      (stream H hi).lookup t v x → (stream H hi).lookup r w y → v ≠ w →
      Proof pos g (power H.ring (H.ring.mulFn v.scale w.scale) K)
        (apartLine (m := (Model.ofBuss (T := T) H baseAx schemaAx)) pos
          (wrap (m := (Model.ofBuss (T := T) H baseAx schemaAx)) pos W x)
          (wrap (m := (Model.ofBuss (T := T) H baseAx schemaAx)) pos W y))

theorem separation (hW : 0 ∉ W) (lib : Library T W) :
    ∃ K, Separation pos i hi W K := by
  obtain ⟨k,cert⟩ := certificates (pos := pos) hi hW lib
  obtain ⟨j,stops⟩ := stop_bound (hp := pos) lib
  obtain ⟨l,steps⟩ := branch_bound (hp := pos) lib
  let C := stopCost k ((budget W+1)*j) + (budget W+1)*l
  let N := 3*(C+C)
  refine ⟨N,?_⟩
  intro D R H Γ σ u hb hs g c hl hu t r v w x y left right hx hy ne
  have singleL (a : H.ring.Word) : Single pos g W k t a :=
    fun _ h _ hz => cert c hl hu left h hz
  have singleR (a : H.ring.Word) : Single pos g W k r a :=
    fun _ h _ hz => cert c hl hu right h hz
  apply Ctx.withWord (H := H) hu t
  intro Δ _ et τ z hz ht
  apply Ctx.withWord (H := H) hz r
  intro Θ _ er ρ a ha hr
  apply Ctx.withWord (H := H) ha v
  intro Λ _ ev π b hb hv
  apply Ctx.withWord (H := H) hb w
  intro Ξ _ ew ψ d hd hw
  suffices h : Compare pos g W N t r v w from h.resolve_left ne x hx y hy
  refine (hv.lift ew).inductNames hw hi hd
    (P := fun _ => Compare pos g W N t r) ?_ ?_ (left.out hx).1 (right.out hy).1
  · intro Ω _ e _ _ hA hB
    exact compare_sig hi W N (hl.lift (et.comp (er.comp (ev.comp (ew.comp e))))) (ht.lift (er.comp (ev.comp (ew.comp e))))
      (hr.lift (ev.comp (ew.comp e))) hA hB
  intro a b _ _ _ _ ih
  exact compare_step (C := C) c left right stops steps (Nat.le_add_right ..)
    (Nat.le_add_left ..) (singleL a) (singleR b) ih

end SIT.FragName.Templates

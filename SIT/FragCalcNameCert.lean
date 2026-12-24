import SIT.FragCalcNameLibrary

/-!
# Internally accepted name certificates at a linear bit budget

For fixed trace and name the induction assertion universally scans
matching rows of that trace, and existentially guesses an accepted proof.
This leaves the predicate positive even when verification is only known
to be positive. Formula formation is obtained directly from printing.
-/
namespace SIT.FragName.Templates
open Semantics RingOps FragModal FragModal.Model FragModal.Replay
open FragCheck.Pattern FragCheck.Pattern.Printed FragCalc.Stable Words
variable {T : Theory} {m : Model T} {g : Syntax m} {hp : T.Positive}
    {v w a b x y t : m.R.Word} {W : List Nat}

theorem IsZero.unique {z i : Bool} (h : IsZero v z) (k : IsZero v i) : z = i := by
  have e := Iff.trans h.symm k
  cases z <;> cases i <;> simp_all

theorem proof_step {C : Nat} {i : Bool} (h : Word.digitName i v w) (ne : w ≠ m.R.word [.v])
    (e : Proof hp g (power m.R w.scale C) (impW hp m a b))
    (d : Proof hp g (power m.R v.scale (3*(C+C))) a) (ok : Ok hp g b) :
    Proof hp g (power m.R w.scale (3*(C+C))) b := by
  apply (e.mp d ok).mono
  rw [← power_add]
  have bound := shrink (hp := hp) h ne (C+C)
  have eq : 3*(C+C) = 2*(C+C)+(C+C) := by omega
  rw [eq,power_add m.R w.scale (2*(C+C))]
  rw [eq] at bound
  exact m.R.mul_le_mul_right _ bound

def Single (hp : T.Positive) (g : Syntax m) (W : List Nat) (K : Nat)
    (t v : m.R.Word) :=
  ∀ x, (m.stream hp).lookup t v x → ∀ z, IsZero v z →
    Proof hp g (power m.R v.scale K) (line hp z (wrap hp W x))

theorem advance_step (c : Closed hp g) (trace : Trace hp g W t)
    {k j : Nat} (initialBound : Proof hp g (power m.R (m.R.emb 16) j)
      (m.R.word (Words.word (initial W))))
    (step : ∀ z b, Fixed hp (.imp (certified W false z) (advanced W z b)) k)
    {C : Nat} (lc : (budget W+1)*k ≤ C) (lj : j ≤ 3*(C+C))
    (ih : ∀ u, u.isName → m.R.LT u.scale v.scale → Single hp g W (3*(C+C)) t u) :
    Single hp g W (3*(C+C)) t v := by
  intro x hx z hz
  by_cases ne : v = m.R.word [.v]
  · subst v
    rw [hz.mp rfl,trace.first hx,base_word,initial_word]
    exact initialBound.mono (power_le_power (m.R.word [.v]) lj)
  obtain ⟨u,y,hy,d,hd,ex⟩ := trace.parent hx ne
  obtain ⟨i,hi⟩ := flag_exists u
  have lt := parent_scale hp hd ne
  have old := ih u hd.1 lt y hy i hi
  obtain ⟨_,ok,le,_⟩ := trace.out hy
  have ly := m.R.trans le (power_mono (R := m.R) (m.R.le_of_lt lt) _)
  have pr := (step i d).apply c hd.2.1 ok ok ly ly
  rw [print,certified,advanced,print_line,print_line,print_prev,print_body] at pr
  rw [hz.unique (hi.next (hp := hp) hd),ex]
  exact proof_step hd ne (pr.mono (power_le_power v lc)) old
    (((ok.next c W d).wrap c W).line c _)

end SIT.FragName.Templates

namespace SIT.FragName.Templates
open FragDef Semantics FragModal FragModal.Replay FragBuss FragCheck.Pattern
variable {D : Type} {R : Ops D} {i : Nat} {H : R.Models i} {Γ : Ctx D}
    {T : Theory} {baseAx : R.graphs.Models T.axioms} {schemaAx : FragCalc.Induction T.allowed R.graphs}
    {pos : T.Positive} {g : Syntax (Model.ofBuss (T := T) H baseAx schemaAx)} {r t v x : WFn H Γ} (hi : 1 ≤ i)
    {σ : Val D} {u : Γ.X} {W : List Nat}

include hi in
theorem proof_sig (hl : LabelSig H Γ (g.labels pos)) {n : Fn Γ} (hn : Num R Γ n)
    (hx : WNum H Γ x) : Sig R Γ (fun j => Proof pos g (n j) (x j)) := by
  unfold Proof
  apply hn.exWord H hi
  intro Δ ρ e p h
  exact (hl.lift e).accept hi h (hx.lift e)

include hi in
theorem wrap_num (W : List Nat) (hx : WNum H Γ x) :
    WNum H Γ (fun j => wrap (m := (Model.ofBuss (T := T) H baseAx schemaAx)) pos W (x j)) :=
  (WNum.word H Γ (headers W)).cat hx hi

include hi in
theorem line_num (z : Bool) (hx : WNum H Γ x) :
    WNum H Γ (fun j => line (m := (Model.ofBuss (T := T) H baseAx schemaAx)) pos z (x j)) :=
  print_num (pos := pos) (baseAx := baseAx) (schemaAx := schemaAx) (f := fun j (_ : Bool) => x j) hi (fun _ => hx) _

include hi in
theorem single_sig (W : List Nat) (K : Nat) (hl : LabelSig H Γ (g.labels pos))
    (ht : WNum H Γ t) (hv : WNum H Γ v) :
    Sig R Γ (fun j => Single pos g W K (t j) (v j)) := by
  apply ht.allLookup hv hi
  intro Δ ρ e x hx
  have zz := (hv.lift e).eq (WNum.word H Δ [.v])
  have code := wrap_num (pos := pos) (baseAx := baseAx) (schemaAx := schemaAx) hi W hx
  have pr (z : Bool) := proof_sig (pos := pos) hi (hl.lift e) ((hv.lift e).scale.power H K) (line_num (pos := pos) (baseAx := baseAx) (schemaAx := schemaAx) hi z code)
  refine ((zz.yes.or (pr false)).and (zz.no.or (pr true))).congr ?_
  intro j
  constructor
  · intro h z hz
    cases z
    · exact h.1.resolve_left fun e => Bool.noConfusion (hz.mp e)
    · exact h.2.resolve_left fun h => h (hz.mpr rfl)
  intro h
  by_cases e' : v (ρ j) = (Model.ofBuss (T := T) H baseAx schemaAx).R.word [.v]
  · exact ⟨Or.inl e',Or.inr (h true (by simp [IsZero,e']))⟩
  · exact ⟨Or.inr (h false (by simp [IsZero,e'])),Or.inl e'⟩

def Certificates (pos : T.Positive) (i : Nat) (hi : 1 ≤ i) (W : List Nat) (K : Nat) :=
  ∀ {D : Type} {R : Ops D} {H : R.Models i} {Γ : Ctx D} {σ : Val D} {u : Γ.X}
      {baseAx : R.graphs.Models T.axioms} {schemaAx : FragCalc.Induction T.allowed R.graphs}
      {g : Syntax (Model.ofBuss (T := T) H baseAx schemaAx)}, Closed pos g →
      LabelSig H Γ (g.labels pos) → Γ.sat σ u →
    ∀ {t v x : H.ring.Word} {z : Bool}, Trace pos g W t →
      (stream H hi).lookup t v x → IsZero (m := (Model.ofBuss (T := T) H baseAx schemaAx)) v z →
      Proof pos g (power H.ring v.scale K)
        (line (m := (Model.ofBuss (T := T) H baseAx schemaAx)) pos z
          (wrap (m := (Model.ofBuss (T := T) H baseAx schemaAx)) pos W x))

theorem certificates (hW : 0 ∉ W) (lib : Library T W) :
    ∃ K, Certificates pos i hi W K := by
  obtain ⟨k,step⟩ := fixed_bound (hp := pos) lib.1
  obtain ⟨j,hj⟩ := Proof.fixed (hp := pos) (initial_proof pos hW)
  let C := (budget W+1)*k+j
  refine ⟨3*(C+C),?_⟩
  intro D R H Γ σ u hb hs g c hl hu t a x z trace ha hz
  apply Ctx.withWord (H := H) hu t
  intro Δ s e τ v hv ht
  apply Ctx.withWord (H := H) hv a
  intro Θ ρ f π y hy w
  refine w.inductName hi hy (P := fun _ => Single pos g W (3*(C+C)) t)
    ?_ ?_ (trace.out ha).1 x ha z hz
  · intro Λ r l b hb
    exact single_sig hi W _ (hl.lift (e.comp (f.comp l))) (ht.lift (f.comp l)) hb
  intro b _ _ ih
  exact advance_step c trace (hj _ _ c) step (Nat.le_add_right _ j)
    (by unfold C;omega) ih

end SIT.FragName.Templates

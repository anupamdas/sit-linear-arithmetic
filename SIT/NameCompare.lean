import SIT.NameInternal

/-!
# Internally accepted proofs separating distinct variable names

A comparison stops at different final bits or when one index is zero.
With two equal final bits the comparison recurs on the two parents.
The induction parameter is a common length bound on the two names.
-/
namespace SIT.NameTemplates
open UniformB NameDescriptions OrdinaryH Scan Semantics.RingOps Stable Form
open Param (Model Ctx WFun Fun)
open ModelSchema.Printed (impW)

variable {m : Model} {x y w v u : m.R.Word} {W : List Nat} {n : m.D}

noncomputable def apartLine (x y : m.R.Word) :=
  print (fun i : Bool => if i then y else x) (apart (arg (.hole false 0)) (arg (.hole true 0)))

theorem print_apart (f : Bool → m.R.Word) (A B : F) :
    print f (apart (arg A) (arg B)) = apartLine (print f A) (print f B) := rfl

def Separation (W : List Nat) (D : Nat) :=
  ∀ {m : Model} {v w x y u : m.R.Word} {n : m.D}, Describes W n v x → Describes W n w y →
    v ≠ w → m.M.le v.scale u.scale → m.M.le w.scale u.scale →
    Proof (power m u.scale D) (apartLine x y)

private theorem pair {A : F} {k : Nat} (h : Fixed A k)
    (hx : Describes W n v x) (hy : Describes W n w y)
    (hv : m.M.le v.scale u.scale) (hw : m.M.le w.scale u.scale) :
    ∃ f, print f (prev W false) = x ∧ print f (prev W true) = y ∧
      Proof (power m u.scale ((cost W+1)*k)) (print f A) := by
  obtain ⟨r,hr,lr,er⟩ := unwrapped hx
  obtain ⟨s,hs,ls,es⟩ := unwrapped hy
  let f (i : Bool) := if i then s else r
  refine ⟨f,?_,?_,?_⟩
  · rw [prev,print_wrap,er]
    rfl
  · rw [prev,print_wrap,es]
    rfl
  let a : m.R.Word := ⟨power m u.scale (cost W+1),m.R.emb 0,by
      have hp (j : Nat) : m.R.Radix (power m u.scale j) := by
        induction j with
        | zero => exact m.R.radix_one
        | succ j ih => exact m.R.radix_mul m.ind ih u.radix
      exact hp _,power_pos u _⟩
  have hu : m.M.le u.scale a.scale := by
    have ht := power_le_power u (show 1 ≤ cost W + 1 by omega)
    rw [power,power,m.R.one_mul] at ht
    exact ht
  rw [← compound]
  refine h m a f (m.R.trans hx.out.1.scale_bound (m.R.trans hv hu)) ?_ ?_
  · intro i
    cases i
    · exact hr
    · exact hs
  · intro i
    cases i
    · exact m.R.trans lr (m.R.trans hx.out.2.2
        (m.R.trans (power_mono hv _) (power_le_power u (Nat.le_succ _))))
    · exact m.R.trans ls (m.R.trans hy.out.2.2
        (m.R.trans (power_mono hw _) (power_le_power u (Nat.le_succ _))))

private noncomputable def stop (W : List Nat) (z : Bool) : F :=
  imp (certified W false z) (imp (certified W true (!z)) (different W))

private noncomputable def branch (W : List Nat) (b c : Bool) : F :=
  if b = c then imp (different W) (disjoint W b b) else disjoint W b c

private theorem branch_bound (lib : Library W) : ∃ k, ∀ b c, Fixed (branch W b c) k := by
  apply fixed_bound
  intro b c
  by_cases h : b = c
  · rw [branch,if_pos h]
    exact lib.2.2.2 b
  · rw [branch,if_neg h]
    exact lib.2.2.1 b c h

private theorem stop_bound (lib : Library W) : ∃ k, ∀ z, Fixed (stop W z) k := by
  obtain ⟨k,h⟩ := fixed_bound (A := fun z _ => stop W z) (fun z _ => lib.2.1 z)
  exact ⟨k,fun z => h z false⟩

private theorem zeroProof {D J : Nat} (certs : Certificates W D)
    (stops : ∀ z, Fixed (stop W z) J)
    (hx : Describes W n v x) (hy : Describes W n w y)
    (hv : m.M.le v.scale u.scale) (hw : m.M.le w.scale u.scale)
    {z : Bool} (hz : IsZero v z) (hz' : IsZero w (!z)) :
    let E := (cost W+1)*J
    Proof (power m u.scale (D+((D+(E+E))+(D+(E+E))))) (apartLine x y) := by
  obtain ⟨f,ex,ey,h⟩ := pair (stops z) hx hy hv hw
  rw [stop,print,print,certified,certified,different,print_apart,print_line,print_line,ex,ey] at h
  have p := (certs hx hz).mono (power_mono hv _)
  have q := (certs hy hz').mono (power_mono hw _)
  have d := (Proof.mp (Proof.mp h p) q)
  simp only [← power_add] at d
  exact d

end SIT.NameTemplates

namespace SIT.NameTemplates
open UniformB NameDescriptions OrdinaryH Scan Semantics.RingOps Stable Form
open Param (Model Ctx WFun Fun)
open ModelSchema.Printed (impW)

variable {Γ : Ctx} {n : Fun Γ} {u x y : WFun Γ}

theorem apartLine_graph (k : Constants Γ) (hx : WNum Γ x) (hy : WNum Γ y) :
    WordGraph Γ (fun m i => apartLine (x m i) (y m i)) := by
  apply NodeCert.print_graph (f := fun i : Bool => if i then y else x) k _
    (apart (arg (.hole false 0)) (arg (.hole true 0)))
  intro i
  cases i
  · exact hx.graph
  · exact hy.graph

private def Compare (W : List Nat) (D : Nat) (m : Model) (n : m.D) (u : m.R.Word) :=
  ∀ v : m.R.Word, m.M.le v.scale u.scale →
  ∀ w : m.R.Word, m.M.le w.scale u.scale → v ≠ w →
  ∀ x : m.R.Word, m.M.le x.scale n → Describes W n v x →
  ∀ y : m.R.Word, m.M.le y.scale n → Describes W n w y →
  ∀ a, m.M.le a n → power m u.scale D = a → m.M.le a n ∧ Proof a (apartLine x y)

private theorem compare_def (W : List Nat) (D : Nat) (h : Within Γ labels n)
    (hn : Num Γ n) (hu : WNum Γ u) :
    Pred Γ (fun m i => Compare W D m (n m i) (u m i)) := by
  apply Pred.allWord h.k hu.scale
  intro Δ ρ e v hv
  apply Pred.allWord (h.k.lift e) (hu.scale.lift e)
  intro Θ τ f w hw
  refine (WNum.eq (hv.lift f) hw).neg.imp ?_
  apply Pred.allWord (h.k.lift (e.comp f)) (hn.lift (e.comp f))
  intro Λ η g x hx
  have a := (e.comp f).comp g
  refine (describes_def W (h.k.lift a) (hn.lift a) (hv.lift (f.comp g)) hx).imp ?_
  apply Pred.allWord (h.k.lift a) (hn.lift a)
  intro Ξ ι r y hy
  have b := a.comp r
  refine (describes_def W (h.k.lift b) (hn.lift b) (hw.lift (g.comp r)) hy).imp ?_
  apply Pred.ball (hn.lift b)
  intro Ω π s d hd
  have c := b.comp s
  exact (hd.scanPower (hu.lift c) (h.k.lift c) D).imp (proof_def (h.lift c)
    hd (hn.lift c) (apartLine_graph (h.k.lift c) (hx.lift (r.comp s)) (hy.lift s)))

end SIT.NameTemplates

namespace SIT.NameTemplates
open UniformB NameDescriptions OrdinaryH Scan Semantics.RingOps Stable Form
open Param (Model)
open ModelSchema.Printed (impW)

variable {m : Model} {x y w v u : m.R.Word} {W : List Nat} {n : m.D}

private theorem compare_step {D J K C : Nat} (certs : Certificates W D)
    (stops : ∀ z, Fixed (stop W z) J) (steps : ∀ b c, Fixed (branch W b c) K)
    (lJ : let E := (cost W+1)*J; D+((D+(E+E))+(D+(E+E))) ≤ C)
    (lK : (cost W+1)*K ≤ C)
    (ih : ∀ t : m.R.Word, m.R.LT t.scale u.scale → Compare W (3*(C+C)) m n t) :
    Compare W (3*(C+C)) m n u := by
  intro v hv w hw ne x lx hx y ly hy a ha he
  subst a
  refine ⟨ha,?_⟩
  by_cases ev : v = m.R.word [.v]
  · have h := zeroProof certs stops hx hy hv hw
      (z := true) (by simp [IsZero,ev]) (by simp [IsZero,← ev,Ne.symm ne])
    exact h.mono (power_le_power u (Nat.le_trans lJ (by omega)))
  by_cases ew : w = m.R.word [.v]
  · have h := zeroProof certs stops hx hy hv hw
      (z := false) (by simp [IsZero,ev]) (by simp [IsZero,ew])
    exact h.mono (power_le_power u (Nat.le_trans lJ (by omega)))
  obtain ⟨b,r,X,lr,dr,hX,ex⟩ := hx.parent ev
  obtain ⟨c,s,Y,ls,ds,hY,ey⟩ := hy.parent ew
  have lru := m.R.trans (m.R.le_of_lt lr) hv
  have lsu := m.R.trans (m.R.le_of_lt ls) hw
  obtain ⟨f,fx,fy,h⟩ := pair (steps b c) hX hY lru lsu
  by_cases e : b = c
  · subst c
    have rs : r ≠ s := by
      intro e
      subst s
      exact ne (dr.unique ds)
    rw [branch,if_pos rfl,print,different,disjoint,print_apart,print_apart,
      print_body,print_body,fx,fy,← ex,← ey] at h
    have lX := m.R.trans (Word.right_le_cat_scale m.ind (m.R.word (part W b)) X)
      (by rw [← ex]; exact lx : m.M.le (m.R.word (part W b) ⋄ X).scale n)
    have lY := m.R.trans (Word.right_le_cat_scale m.ind (m.R.word (part W b)) Y)
      (by rw [← ey]; exact ly : m.M.le (m.R.word (part W b) ⋄ Y).scale n)
    have aux (t : m.R.Word) (lt : m.R.LT t.scale u.scale)
        (hrt : m.M.le r.scale t.scale) (hst : m.M.le s.scale t.scale)
        (sh : m.M.le (power m t.scale 3) (power m u.scale 2)) :
        Proof (power m u.scale (3*(C+C))) (apartLine x y) := by
      have htn := m.R.trans (power_mono (m.R.le_of_lt lt) _) ha
      have g := (ih t lt r hrt s hst rs X lX hX Y lY hY _ htn rfl).2
      have d : Proof (power m u.scale C) (impW m (apartLine X Y) (apartLine x y)) :=
        h.mono (power_le_power u lK)
      apply (d.mp g).mono
      have hp := power_mono sh (C+C)
      rw [compound,compound] at hp
      have eq : 3*(C+C) = 2*(C+C)+(C+C) := by omega
      rw [← power_add,eq,power_add m u.scale (2*(C+C))]
      rw [eq] at hp
      exact m.R.mul_le_mul_right _ hp
    rcases m.R.total r.scale s.scale with le|le
    · exact aux s (m.R.lt_of_lt_of_le ls hw) le (m.R.refl _)
        (m.R.trans (digit_shrink ds ew) (power_mono hw 2))
    · exact aux r (m.R.lt_of_lt_of_le lr hv) (m.R.refl _) le
        (m.R.trans (digit_shrink dr ev) (power_mono hv 2))
  rw [branch,if_neg e,disjoint,print_apart,print_body,print_body,fx,fy,← ex,← ey] at h
  exact h.mono (power_le_power u (Nat.le_trans lK (by omega)))

end SIT.NameTemplates

namespace SIT.NameTemplates
open UniformB NameDescriptions OrdinaryH Scan
open Param (Model)

/-- For all internal names and descriptions, a bound linear in the
    longer unary spelling suffices to prove disjointness in ordinary H. -/
theorem separation {W : List Nat} (hw : 0 ∉ W) (lib : Library W) : ∃ D, Separation W D := by
  obtain ⟨D,hD⟩ := certificates hw lib
  obtain ⟨J,hJ⟩ := stop_bound lib
  obtain ⟨K,hK⟩ := branch_bound lib
  let E := (cost W+1)*J
  let C := (D+((D+(E+E))+(D+(E+E)))) + (cost W+1)*K
  let R := 3*(C+C)
  have aux (m : Model) (r : m.D) (u : m.R.Word) :
      m.M.le u.scale r → Compare W R m r u := by
    apply wordInductionCtx ReplayInput.k ReplayInput.bound (by decide)
      (P := fun m i t => Compare W R m i.1 t) ?_
      m (ReplayInput.vals m r u u u) (r,u,u,u) (ReplayInput.sat m r u u u)
    · intro t _ ih
      exact compare_step (C := C) hD hJ hK (Nat.le_add_right ..) (Nat.le_add_left ..) ih
    · intro Δ ρ e w h
      exact compare_def W R (ReplayInput.within.lift e) (ReplayInput.bound.lift e) h
  refine ⟨R,?_⟩
  intro m v w x y u n hx hy ne hv hw
  let r := m.R.addFn (m.R.addFn n u.scale)
    (m.R.addFn (m.R.addFn x.scale y.scale) (power m u.scale R))
  have hn : m.M.le n r := m.R.trans (m.R.le_add_right ..) (m.R.le_add_right ..)
  have hu : m.M.le u.scale r := m.R.trans (m.R.le_add_left ..) (m.R.le_add_right ..)
  have l : m.M.le (m.R.addFn x.scale y.scale) r :=
    m.R.trans (m.R.le_add_right ..) (m.R.le_add_left ..)
  have lx := m.R.trans (m.R.le_add_right ..) l
  have ly := m.R.trans (m.R.le_add_left ..) l
  have hl : m.M.le (power m u.scale R) r := m.R.trans (m.R.le_add_left ..) (m.R.le_add_left ..)
  exact (aux m r u hu v hv w hw ne x lx (hx.mono hn) y ly (hy.mono hn) _ hl rfl).2

end SIT.NameTemplates

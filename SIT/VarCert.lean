import SIT.VarTemplate

/-!
# Internal name certificates for all node modes

Only the last binary digit of a nonzero name must be inspected.
Each output proof uses a certificate for the parent and one fixed
template, uniformly for all internal names.
-/
namespace SIT.VarCert
open Form Semantics.RingOps Scan Stable
open Param (Model)
open NameTemplates (Proof prev certified unwrapped print_wrap print_line print_body)
open NameDescriptions (Describes cost)
open NodeCert (Mode Named varTest line line_print)
open ModelSchema.Printed (impW)

variable {m : Model} {v w x y : m.R.Word} {n : m.D}
  {s : Mode} {W : List Nat} {d : Op} {C D E : Nat}

def Case (W : List Nat) (E : Nat) :=
  ∀ {m : Model} {n : m.D} {v x : m.R.Word}, Describes W n v x → ∀ s, Named s m v →
    Proof (power m v.scale E) (line (varTest s) x)

def Step (W : List Nat) (d : Op) (s : Mode) (E : Nat) :=
  ∀ {m : Model} {n : m.D} {w y v x : m.R.Word},
    Describes W n w y → m.M.le w.scale v.scale →
    (∀ f : Bool → m.R.Word, print f (prev W false) = y → print f (out W d) = x) →
    Proof (power m v.scale E)
      (impW m (NameTemplates.line (flag d) y) (line (varTest (mode d s)) x))

theorem Step.mono (h : Step W d s C) (e : C ≤ E) : Step W d s E :=
  fun {_ _ _ _ v _} hy hl he => (h hy hl he).mono (power_le_power v e)

theorem step (h : Stable Arithmetic.base (block W d s)) : ∃ E, Step W d s E := by
  obtain ⟨k,hk⟩ := h.fits
  refine ⟨(cost W+1)*k,?_⟩
  intro m n w y v x hy hl he
  obtain ⟨r,hr,le,eq⟩ := unwrapped hy
  have hv : m.M.le v.scale (power m v.scale (cost W+1)) := by
    have ht := power_le_power v (show 1 ≤ cost W + 1 by omega)
    rw [power,power,m.R.one_mul] at ht
    exact ht
  have ub := m.R.trans le (m.R.trans hy.out.2.2
    (m.R.trans (power_mono hl _) (power_le_power v (Nat.le_succ _))))
  have hb : m.M.le (m.R.emb 16) (power m v.scale (cost W+1)) :=
    m.R.trans hy.out.1.scale_bound (m.R.trans hl hv)
  have hp := hk m _ (fun _ => r) hb (fun _ => hr) (fun _ => ub)
  change Proof (power m (power m v.scale (cost W+1)) k)
    (impW m (print (fun _ : Bool => r) (certified W false (flag d)))
     (print (fun _ : Bool => r) (NodeCert.cert (varTest (mode d s))
       ((fol Bool).atVar 0 (out W d))))) at hp
  have er : print (fun _ : Bool => r) (prev W false) = y :=
    (print_wrap W _ _).trans eq.symm
  rw [compound,certified,print_line,line_print,er,he _ er] at hp
  exact hp

private theorem finite (xs : List (Op × Mode)) :
    ∃ ys : List Nat, ∀ W, 0 ∉ W → (∀ i ∈ ys, i ≠ 0 → i ∈ W) →
      ∃ C, ∀ i ∈ xs, Step W i.1 i.2 C := by
  induction xs with
  | nil => exact ⟨[],fun _ _ _ => ⟨0,by simp⟩⟩
  | cons i is ih =>
    obtain ⟨ys,f⟩ := stable i.1 i.2
    obtain ⟨zs,g⟩ := ih
    refine ⟨ys ++ zs,?_⟩
    intro W hw h
    obtain ⟨C,hC⟩ := step (f W hw (fun j hj => h j (List.mem_append_left _ hj)))
    obtain ⟨D,hD⟩ := g W hw (fun j hj => h j (List.mem_append_right _ hj))
    refine ⟨C+D,?_⟩
    intro j hj
    rcases List.mem_cons.mp hj with rfl | h'
    · exact hC.mono (Nat.le_add_right _ _)
    · exact Step.mono (hD j h') (Nat.le_add_left _ _)

theorem steps :
    ∃ ys : List Nat, ∀ W, 0 ∉ W → (∀ i ∈ ys, i ≠ 0 → i ∈ W) →
      ∃ C, ∀ d s, Step W d s C := by
  let ops : List Op := [.initial,.digit false false,.digit false true,
    .digit true false,.digit true true]
  let modes : List Mode := [.plain,.bounded,.absent]
  obtain ⟨ys,f⟩ := finite (ops.flatMap fun d => modes.map (fun s => (d,s)))
  refine ⟨ys,?_⟩
  intro W hw h
  obtain ⟨C,hC⟩ := f W hw h
  refine ⟨C,?_⟩
  intro d s
  apply hC (d,s)
  have hd : d ∈ ops := by
    cases d with
    | initial => simp [ops]
    | digit z b => cases z <;> cases b <;> simp [ops]
  have hs : s ∈ modes := by cases s <;> simp [modes]
  exact List.mem_flatMap.mpr ⟨d,hd,List.mem_map.mpr ⟨s,hs,rfl⟩⟩

theorem mode_digit {z b : Bool} (hz : NameTemplates.IsZero w z) (hd : Word.digitName b w v)
    (hn : Named s m v) : varTest (mode (.digit z b) s) = varTest s := by
  simp only [mode]
  split
  · next eb =>
    obtain ⟨rfl,rfl⟩ := Bool.and_eq_true _ _ |>.mp eb
    cases s with
    | plain | bounded => rfl
    | absent =>
      rw [hz.mpr rfl] at hd
      exact (hn.2 rfl (hd.unique (Word.digitName.standard m.ind m.R true 0))).elim
  · rfl

theorem run (h : ∀ d s, Step W d s C) (certify : NameTemplates.Certificates W D) :
    Case W (D + (C+C)) := by
  intro m n v x hx s hn
  rw [power_add,power_add]
  by_cases hv : v = m.R.word [.v]
  · have t := h .initial s (x := x) hx (m.R.refl _) (fun _ e => e)
    exact t.mp (certify (z := true) hx ⟨fun _ => rfl,fun _ => hv⟩)
  obtain ⟨b,w,y,lt,hd,hy,e⟩ := hx.parent hv
  obtain ⟨z,hz⟩ := NameTemplates.flag_exists w
  have t := h (.digit z b) s (x := x) hy (m.R.le_of_lt lt) (by
    intro f hf
    rw [out,print_body,hf,e])
  rw [mode_digit hz hd hn] at t
  exact t.mp ((certify hy hz).mono (power_mono (m.R.le_of_lt lt) D))

theorem complete :
    ∃ xs : List Nat, ∀ W, 0 ∉ W → (∀ i ∈ xs, i ≠ 0 → i ∈ W) → ∃ E, Case W E := by
  obtain ⟨xs,h⟩ := steps
  obtain ⟨ys,g⟩ := NameTemplates.library
  refine ⟨xs ++ ys,?_⟩
  intro W hw hs
  obtain ⟨_,hc⟩ := h W hw (fun i hi => hs i (List.mem_append_left _ hi))
  have lib := g W hw (fun i hi => hs i (List.mem_append_right _ hi))
  obtain ⟨_,hd⟩ := NameTemplates.certificates hw lib
  exact ⟨_,run hc hd⟩

end SIT.VarCert

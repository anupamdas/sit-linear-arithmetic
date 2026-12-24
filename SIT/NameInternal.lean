import SIT.NameProof
import SIT.CertDef

/-!
# Internally accepted proofs of name certificates

The induction assertion quantifies over the description, proof budget
and proof word. The enclosing scale bound names all three, including the
bound required by the ordinary structural checker. In a recursive call the
description is a suffix and the unary name has strictly smaller scale.
-/
namespace SIT.NameTemplates
open UniformB NameDescriptions OrdinaryH Scan Semantics.RingOps
open Param (Model Ctx WFun Fun)
variable {Γ : Ctx} {p n : Fun Γ} {x v : WFun Γ}

theorem line_graph (k : Constants Γ) (hx : WNum Γ x) (z : Bool) :
    WordGraph Γ (fun m i => line z (x m i)) :=
  NodeCert.print_graph (f := fun _ => x) k (fun _ => hx.graph) (cert z (arg (.hole false 0)))

theorem proof_def (h : Within Γ labels n) (hp : Num Γ p)
    (hn : Num Γ n) (g : WordGraph Γ x) :
    Pred Γ (fun m i => m.M.le (p m i) (n m i) ∧ Proof (p m i) (x m i)) := by
  refine Pred.congr ((hp.le hn).and (Pred.exWord h.k hp
    (p := fun m i q => ∃ y : m.R.Word, m.M.le y.scale (p m i) ∧ x m i = y ∧
      (m.R.stream m.ind).accept (UniformB.cap m (labels m) (n m i)) q y) ?_)) ?_
  · intro Δ ρ e q hq
    apply Pred.exWord (h.k.lift e) (hp.lift e)
    intro Θ τ d y hy
    exact (g.test (e.comp d) hy).and ((h.lift (e.comp d)).accept (hq.lift d) hy)
  · intro m i
    refine and_congr_right fun le => ?_
    constructor
    · rintro ⟨q,hq,y,_,rfl,t⟩
      exact ⟨q,hq,(accept_cap m (labels m) (m.R.trans hq le)).mp t⟩
    · rintro ⟨q,hq,t⟩
      have ub := Word.member_scale m.ind ((m.R.stream m.ind).accept_member (labels m) t)
      exact ⟨q,hq,_,m.R.trans ub hq,rfl,(accept_cap m (labels m) (m.R.trans hq le)).mpr t⟩

def Stage (W : List Nat) (D : Nat) (m : Model) (n : m.D) (v : m.R.Word) :=
  ∀ x : m.R.Word, m.M.le x.scale n → Describes W n v x →
  ∀ a, m.M.le a n → power m v.scale D = a →
  ∀ z : Bool, IsZero v z → m.M.le a n ∧ Proof a (line z x)

theorem isZero_def (k : Constants Γ) (hv : WNum Γ v) (z : Bool) :
    Pred Γ (fun m i => IsZero (v m i) z) := by
  cases z
  · exact (hv.literal k [.v]).neg.congr fun _ _ => by simp [IsZero]
  · exact (hv.literal k [.v]).congr fun _ _ => by simp [IsZero]

theorem stage_def (W : List Nat) (D : Nat) (h : Within Γ labels n)
    (hn : Num Γ n) (hv : WNum Γ v) :
    Pred Γ (fun m i => Stage W D m (n m i) (v m i)) := by
  apply Pred.allWord h.k hn
  intro Δ ρ e x hx
  refine (describes_def W (h.k.lift e) (hn.lift e) (hv.lift e) hx).imp ?_
  apply Pred.ball (hn.lift e)
  intro Θ τ d a ha
  have f := e.comp d
  have k := h.k.lift f
  refine (ha.scanPower (hv.lift f) k D).imp ?_
  have piece (z : Bool) := (isZero_def k (hv.lift f) z).imp
    (proof_def (h.lift f) ha (hn.lift f) (line_graph k (hx.lift d) z))
  refine ((piece false).and (piece true)).congr ?_
  intro m i
  exact ⟨fun ⟨f,g⟩ z => by cases z <;> assumption,fun l => ⟨l false,l true⟩⟩

end SIT.NameTemplates

namespace SIT.NameTemplates
open UniformB NameDescriptions OrdinaryH Scan Semantics.RingOps
open Param (Model)
variable {m : Model} {v x : m.R.Word} {n : m.D} {W : List Nat}

theorem IsZero.unique {z b : Bool} (h : IsZero v z) (g : IsZero v b) : z = b := by
  have e := Iff.trans h.symm g
  cases z <;> cases b <;> simp_all

def Certificates (W : List Nat) (D : Nat) :=
  ∀ {m : Model} {v x : m.R.Word} {n : m.D} {z : Bool}, Describes W n v x →
    IsZero v z → Proof (power m v.scale D) (line z x)

/-- A fixed linear bit budget in the length of the unary name suffices
    for the complete ordinary proof, uniformly in the model. -/
theorem certificates (hw : 0 ∉ W) (lib : Library W) : ∃ D, Certificates W D := by
  obtain ⟨C,hC⟩ := lift_rate lib
  obtain ⟨k,hk⟩ := Proof.fixed (initial_proof hw)
  let D := 3*((C+k)+(C+k))
  have aux (m : Model) (r : m.D) (v : m.R.Word) :
      m.M.le v.scale r → Stage W D m r v := by
    apply wordInductionCtx ReplayInput.k ReplayInput.bound (by decide)
      (P := fun m i w => Stage W D m i.1 w) ?_
      m (ReplayInput.vals m r v v v) (r,v,v,v) (ReplayInput.sat m r v v v)
    · intro w _ ih x hx hd a ha he z hz
      subst a
      refine ⟨ha,?_⟩
      by_cases hw' : w = m.R.word [.v]
      · subst w
        rw [hz.mp rfl,hd.zero,initial_word]
        exact (hk m).mono (power_le_power (m.R.word [.v]) (show k ≤ D by unfold D; omega))
      obtain ⟨b,t,y,lt,d,hy,e⟩ := hd.parent hw'
      obtain ⟨i,hi⟩ := flag_exists t
      rw [hz.unique (hi.next d)]
      have ly : m.M.le y.scale r := m.R.trans
        (Word.right_le_cat_scale m.ind (m.R.word (part W b)) _) (by rw [e] at hx; exact hx)
      have ht := m.R.trans (power_mono (m.R.le_of_lt lt) D) ha
      exact proof_step d hw' ((hC (z := i) hy hd d hw').mono
        (power_le_power w (Nat.le_add_right C k))) (ih t lt y ly hy _ ht rfl i hi).2
    · intro Δ ρ e w h
      exact stage_def W D (ReplayInput.within.lift e) (ReplayInput.bound.lift e) h
  refine ⟨D,?_⟩
  intro m v x n z hd hz
  let r := m.R.addFn (m.R.addFn n v.scale) (m.R.addFn x.scale (power m v.scale D))
  have hn : m.M.le n r := m.R.trans (m.R.le_add_right ..) (m.R.le_add_right ..)
  have hv : m.M.le v.scale r := m.R.trans (m.R.le_add_left ..) (m.R.le_add_right ..)
  have hx : m.M.le x.scale r := m.R.trans (m.R.le_add_right ..) (m.R.le_add_left ..)
  have hl : m.M.le (power m v.scale D) r := m.R.trans (m.R.le_add_left ..) (m.R.le_add_left ..)
  exact (aux m r v hv x hx (hd.mono hn) _ hl rfl z hz).2

end SIT.NameTemplates

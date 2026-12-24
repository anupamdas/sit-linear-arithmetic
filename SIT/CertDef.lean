import SIT.NodeCert
import SIT.BodyTyped
import SIT.ReplayBlocks

/-!
# The invariant for first-pass Hilbert certificates

A row is backed by a proof of unique existence and formation. Two
additional lines are required when the original key is bounded or
omits variable 1. The proof is an ordinary good stream.
-/
namespace SIT.NodeCert
open Semantics RingOps UniformB Scan OrdinaryH Form
open Param (Model Ctx Ext Proj WFun Fun Rel)
open Scan.Grammar (counts)
open SIT.WordReplay

variable {Γ : Ctx} {n : Fun Γ} {x y q t : WFun Γ} {m : Model}

private def restricted (Γ : Ctx) (h : Rel Γ) : Ctx where
  X m := {x : Γ.X m // h m x}
  names := Γ.names
  sat m σ x := Γ.sat m σ x.val
  localize h e := Γ.localize h e

private theorem assuming {p h : Rel Γ} (d : Pred Γ h)
    (f : ∀ {Δ : Ctx} {ρ : Proj Δ Γ}, Ext Δ Γ ρ → (∀ m x, h m (ρ m x)) →
      Pred Δ (fun m x => p m (ρ m x))) :
    Pred Γ (fun m x => h m x ∧ p m x) := by
  have e : Ext (restricted Γ h) Γ (fun _ x => x.val) := ⟨fun _ a => a,fun a => a⟩
  obtain ⟨A,b,u,v,a⟩ := d
  obtain ⟨B,c,w,z,g⟩ := f e (fun _ x => x.property)
  refine ⟨conj A B,by simp [conj,Form.bounded,b,c],by simp [conj,vars,u,w],
    fun i hi => ⟨v _ hi,z _ hi⟩,?_⟩
  intro m σ x hx
  rw [Str.sat_conj,a _ _ _ hx]
  exact and_congr_right (fun h => g m σ ⟨x,h⟩ hx)

private theorem withTag {p : Rel Γ} (k : Constants Γ) (d : Words.Tok)
    (h : ∀ {Δ : Ctx} {ρ : Proj Δ Γ}, Ext Δ Γ ρ →
      WNum Δ (fun m _ => m.R.word [d]) → Pred Δ (fun m x => p m (ρ m x))) :
    Pred Γ p := by
  refine Pred.congr (p := fun m x => ∃ a, m.M.le a (m.R.emb 16) ∧
    a = m.R.emb (Words.digit d) ∧ p m x) ?_ ?_
  · apply Pred.bex k.sixteen
    intro Δ ρ e a ha
    apply assuming (ha.eqEmb (k.lift e) _)
    intro Θ τ g he
    refine h (e.comp g) ⟨k.sixteen.lift (e.comp g),?_⟩
    obtain ⟨i,hi,h1,f⟩ := ha.lift g
    exact ⟨i,hi,h1,fun m σ x hx => (f m σ x hx).trans (he m x)⟩
  · intro m x
    exact ⟨fun ⟨_,_,_,g⟩ => g,fun g => ⟨_,(m.R.le _ _).mpr
      (Nat.le_trans (Nat.le_of_lt (Words.digit_lt d)) (by decide)),rfl,g⟩⟩

theorem good_def (k : Constants Γ) (hn : Num Γ n) (hq : WNum Γ q) :
    Pred Γ (fun m e => m.M.le (Scan.cap (q m e)) (n m e) ∧ Good (labels m) (q m e)) := by
  apply assuming (hq.scanCapLe hn k)
  intro Δ ρ f hf
  apply withTag (k.lift f) .imp
  intro Θ τ g hi
  apply withTag (k.lift (f.comp g)) .all
  intro Ω σ j ha
  have e := (f.comp g).comp j
  have captest : ModelSchema.Bounded Ω (fun m u =>
      (tests m).cap (q m (ρ m (τ m (σ m u)))).scale) := by
    apply MatrixScan.tests_within (form := counts.form) (k.lift e) (hq.scale.lift e)
    intro Λ κ l a hx
    refine ((hx.scale.le (hq.scale.lift (e.comp l))).and
      (counts.form_def (k.lift (e.comp l)) (hn.lift (e.comp l)) hx)).congr ?_
    intro m u
    exact and_congr_right (fun le => and_iff_right (m.R.trans (cap_mono le) (hf m _)))
  have inside : Within Ω labels (fun m u => (q m (ρ m (τ m (σ m u)))).scale) :=
    captest.within (hq.scale.lift e) (hi.lift j) ha
  exact (inside.good (hq.lift e)).congr
    (fun m u => good_cap m (labels m) (m.R.refl _))

theorem print_graph {P : Type} (k : Constants Γ) {f : P → WFun Γ}
    (hf : ∀ i, WordGraph Γ (f i)) (A : Form P) :
    WordGraph Γ (fun m e => Stable.print (fun i => f i m e) A) := by
  induction A with
  | hole i => exact hf i
  | atom a => exact WordGraph.word k (Words.atomWord a)
  | neg _ h => exact WordGraph.cat k (WordGraph.token k .neg) h
  | imp _ _ h g => exact WordGraph.cat k (WordGraph.token k .imp) (WordGraph.cat k h g)
  | iff _ _ h g => exact WordGraph.cat k (WordGraph.token k .iff) (WordGraph.cat k h g)
  | all i _ h =>
    exact WordGraph.cat k (WordGraph.token k .all)
      (WordGraph.cat k (WordGraph.word k (Words.varWord i)) h)
  | bd i j _ h =>
    exact WordGraph.cat k (WordGraph.token k .bd)
      (WordGraph.cat k (WordGraph.word k (Words.varWord i))
        (WordGraph.cat k (WordGraph.word k (Words.varWord j)) h))

theorem line_graph (k : Constants Γ) (hx : WNum Γ x) (F : Fm) :
    WordGraph Γ (fun m e => line F (x m e)) :=
  print_graph (f := fun _ => x) k (fun _ => hx.graph) (leaf F)

noncomputable def bdTest : Fm := conj Aux.isForm Aux.isBounded
noncomputable def absTest : Fm := conj Aux.isForm Aux.isAbsent

def Selected (a : m.R.Word) (F : Fm) : Prop :=
  F = Aux.isForm ∨ MatrixScan.Bounded a ∧ F = bdTest ∨ MatrixScan.Absent a ∧ F = absTest

def Certified (t q : m.R.Word) : Prop :=
  ∀ a b, (m.R.stream m.ind).lookup t a b →
    ∀ F, Selected a F → (m.R.stream m.ind).member q (line F b)

theorem selected_def (k : Constants Γ) (hq : WNum Γ q) (hx : WNum Γ x) (hy : WNum Γ y) :
    Pred Γ (fun m e => ∀ F, Selected (x m e) F →
      (m.R.stream m.ind).member (q m e) (line F (y m e))) := by
  have item (F : Fm) := member_graph k hq (line_graph k hy F)
  refine ((item Aux.isForm).and (((hx.bounded k).imp (item bdTest)).and
    ((hx.absent k).imp (item absTest)))).congr ?_
  intro m e
  constructor
  · rintro ⟨f,b,a⟩ _ (rfl | ⟨h,rfl⟩ | ⟨h,rfl⟩)
    · exact f
    · exact b h
    · exact a h
  · exact fun h => ⟨h _ (.inl rfl),fun b => h _ (.inr (.inl ⟨b,rfl⟩)),
      fun a => h _ (.inr (.inr ⟨a,rfl⟩))⟩

theorem certified_def (k : Constants Γ) (ht : WNum Γ t) (hq : WNum Γ q) :
    Pred Γ (fun m e => Certified (t m e) (q m e)) := by
  refine (ht.allRows k (P := fun m e _ a b => ∀ F, Selected a F →
    (m.R.stream m.ind).member (q m e) (line F b)) ?_).congr ?_
  · intro Δ ρ f _ a b _ ha hb
    exact selected_def (k.lift f) (hq.lift f) ha hb
  · intro m e
    exact ⟨fun h a b ⟨r,hr⟩ => h r a b hr,fun h r a b hr => h a b ⟨r,hr⟩⟩

end SIT.NodeCert

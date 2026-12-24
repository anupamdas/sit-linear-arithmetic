import Modal.System
import Rank.TwinOutcomes

/-! # The uniform substitution and literal separation of its images -/
namespace SIT.Modal
open Blocks SIT.Semantics SIT.Words
open Rank.Joint (F)
open Rank.Segmented (D)
open Expr
noncomputable section

def checker : Op → Graph.Test
  | .flat => Blocks.Parser.Flat.printed .pind
  | .seg => Blocks.Parser.printed .pind

abbrev applyBox (j : Op) := B (checker j)
def theta (i : ℕ) : Fm := .all (i+3) .bot
def delta (i : ℕ) : Fm := .neg (F (theta i))
def witness (i : ℕ) : Fm := F (delta i)

def Sentence (A : Fm) := A.WF ∧ ∀ i, A.Fresh i
def Sub (s : ℕ → Fm) := ∀ i, Sentence (s i)
def ar (s : ℕ → Fm) : Form → Fm
  | var i => s i
  | falsity => .bot
  | neg a => .neg (ar s a)
  | arr a b => .imp (ar s a) (ar s b)
  | box j a => applyBox j (ar s a)
abbrev star := ar witness

theorem witness_sentences : Sub witness := fun _ =>
  ⟨B_wf _ _,B_closed _ _⟩

theorem arithmetic {s : ℕ → Fm} (t : Sub s) (a : Form) : Sentence (ar s a) := by
  induction a with
  | var i => exact t i
  | falsity =>
    refine ⟨trivial,fun i => ?_⟩
    simp [ar,SIT.Form.bot,SIT.Form.eq,SIT.Form.Fresh,Atom.vars]
    exact Classical.em _
  | neg a ih => exact ⟨ih.1,fun i => ih.2 i⟩
  | arr a b h k => exact ⟨⟨h.1,k.1⟩,fun i => ⟨h.2 i,k.2 i⟩⟩
  | box j a _ => exact ⟨B_wf _ _,B_closed _ _⟩

theorem literal (t : Graph.Test) (a : Fm) :
    B t a = .all 2 (.imp (Numeral.num 2 (code a)) (.ex 3 t.check)) := rfl

theorem recover {t u : Graph.Test} {a b : Fm} (e : B t a = B u b) :
    a = b ∧ t.check = u.check := by
  rw [literal,literal u] at e
  obtain ⟨p,q⟩ := SIT.Form.imp.inj (SIT.Form.all.inj e).2
  have v := congrArg SIT.Form.len p
  rw [Numeral.num_len,Numeral.num_len,if_neg (by decide : 2 ≠ (0:ℕ))] at v
  have w : code a = code b := Nat.eq_of_mul_eq_mul_left (by decide : 0 < 23) (Nat.add_right_cancel (Nat.add_right_cancel v))
  refine ⟨code_inj w,?_⟩
  exact SIT.Form.neg.inj (SIT.Form.all.inj (SIT.Form.neg.inj q)).2

theorem different : (checker .flat).check ≠ (checker .seg).check := by
  intro e
  have g : F .bot = D .bot := by
    change B (checker .flat) _ = B (checker .seg) _
    rw [literal,literal (checker .seg),e]
  obtain ⟨_,⟨x⟩,M,_,h,q⟩ := Rank.Face.distinguish
  have r : M.Valid (F .bot) := g.symm ▸ (show M.Valid (D .bot) from q)
  exact h (fun _ => x) (r _)

theorem recoverBox {i j : Op} {a b : Fm} (e : applyBox i a = applyBox j b) :
    i = j ∧ a = b := by
  obtain ⟨p,q⟩ := recover e
  refine ⟨?_,p⟩
  cases i <;> cases j
  · rfl
  · exact (different q).elim
  · exact (different q.symm).elim
  · rfl

theorem notHead (a : Form) {i : ℕ} (h : i ≠ 2) (u : Fm) :
    star a ≠ .all i u := by
  cases a with
  | var k => exact fun e => h (SIT.Form.all.inj (e.symm.trans (literal _ _))).1
  | box j b => exact fun e => h (SIT.Form.all.inj (e.symm.trans (literal _ _))).1
  | _ => intro e; cases e

theorem noTheta (a : Form) (i : ℕ) : star a ≠ theta i :=
  notHead a (by omega : i+3 ≠ 2) _

theorem noFTheta (a : Form) (i : ℕ) : star a ≠ F (theta i) := by
  cases a with
  | var j =>
    intro h
    have e : delta j = theta i := (recover h).1
    cases e
  | box j b => exact fun h => noTheta b i (recover h).1
  | _ => intro e; cases e

theorem noDelta (a : Form) (i : ℕ) : star a ≠ delta i := by
  cases a with
  | neg b => exact fun e => noFTheta b i (SIT.Form.neg.inj e)
  | _ => intro e; cases e

theorem delta_inj {i j} (h : delta i = delta j) : i = j := by
  have g : theta i = theta j := (recover (SIT.Form.neg.inj h)).1
  exact Nat.add_right_cancel (SIT.Form.all.inj g).1

theorem star_injective : Function.Injective star := by
  intro a
  induction a with
  | var i =>
    rintro (_|_|_|_|_) e
    · exact congrArg var (delta_inj (recover e).1)
    · cases e
    · cases e
    · cases e
    · exact (noDelta _ _ (recover e.symm).1).elim
  | falsity =>
    rintro (_|_|_|_|_) e
    · cases e
    · rfl
    · exact (notHead _ (by decide : 0 ≠ 2) _ (SIT.Form.neg.inj e.symm)).elim
    · cases e
    · cases e
  | neg a ih =>
    rintro (_|_|_|_|_) e
    · cases e
    · exact (notHead a (by decide : 0 ≠ 2) _ (SIT.Form.neg.inj e)).elim
    · exact congrArg neg (ih (SIT.Form.neg.inj e))
    · cases e
    · cases e
  | arr a b ih kh =>
    rintro (_|_|_|_|_) e
    · cases e
    · cases e
    · cases e
    · obtain ⟨p,q⟩ := SIT.Form.imp.inj e
      exact congrArg₂ arr (ih p) (kh q)
    · cases e
  | box j a ih =>
    rintro (_|_|_|_|_) e
    · exact (noDelta a _ (recover e).1).elim
    · cases e
    · cases e
    · cases e
    · obtain ⟨p,q⟩ := recoverBox e
      exact congrArg₂ box p (ih q)

theorem theta_unprovable (i : ℕ) : ¬Proves S (theta i) := by
  intro p
  exact sound standard_models p (fun _ => 0) 0 (fun _ => rfl)

theorem delta_unprovable (i : ℕ) : ¬Proves S (delta i) := by
  obtain ⟨_,⟨x⟩,M,t,q⟩ := (Rank.Joint.flat_traces (fun _ => True)).mpr (by simp)
  intro p
  exact sound t p (fun _ => x) ((q _ _).mpr trivial)

end
end SIT.Modal

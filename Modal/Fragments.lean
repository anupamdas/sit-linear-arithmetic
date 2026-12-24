import Modal.Truth
/-! # Conservativity and the exact two unimodal logics -/
namespace SIT.Modal
open Blocks Expr
noncomputable section

def embed (j : Op) : Mono → Form
  | var i => var i
  | falsity => falsity
  | neg a => neg (embed j a)
  | arr a b => arr (embed j a) (embed j b)
  | box _ a => box j (embed j a)

def top : Mono := arr falsity falsity

def project (j : Op) : Form → Mono
  | var i => var i
  | falsity => falsity
  | neg a => neg (project j a)
  | arr a b => arr (project j a) (project j b)
  | box .flat a => box () (project j a)
  | box .seg a => match j with
    | .flat => top
    | .seg => box () (project j a)

theorem retract (j : Op) (a : Mono) : project j (embed j a) = a := by
  induction a with
  | box _ a ih => cases j <;> simp only [embed,project,ih]
  | _ => simp_all only [embed,project]

theorem Taut.embed_taut {a : Mono} (h : Taut a) (j : Op) : Taut (embed j a) := by
  intro w e
  exact h (fun u => w (embed j u)) ⟨e.ff,fun _ => e.no _,fun _ _ => e.arrow ..⟩

theorem Taut.project_taut {a : Form} (h : Taut a) (j : Op) : Taut (project j a) := by
  intro w e
  exact h (fun u => w (project j u)) ⟨e.ff,fun _ => e.no _,fun _ _ => e.arrow ..⟩

theorem upFlat {a : Mono} (h : N a) : L (embed .flat a) := by
  induction h with
  | pc t => exact .pc (t.embed_taut _)
  | extra e => cases e
  | mp _ _ h t => exact .mp h t
  | nec _ _ h => exact .nec .flat h

theorem upSeg {a : Mono} (h : K a) : L (embed .seg a) := by
  induction h with
  | pc t => exact .pc (t.embed_taut _)
  | extra e =>
    obtain ⟨a,b,rfl⟩ := e
    exact .extra (.kd (embed .seg a) (embed .seg b))
  | mp _ _ h t => exact .mp h t
  | nec _ _ h => exact .nec .seg h

theorem top_true (w : Mono → Prop) (h : Boolean w) : w top :=
  (h.arrow ..).mpr id

theorem downFlat {a : Form} (h : L a) : N (project .flat a) := by
  induction h with
  | pc t => exact .pc (t.project_taut _)
  | extra e =>
    cases e with
    | kd a b => exact .pc fun w u => (u.arrow top (arr top top)).mpr fun _ => (u.arrow top top).mpr id
    | inclusion a => exact .pc fun w u => (u.arrow _ top).mpr fun _ => top_true w u
  | mp _ _ p q => exact .mp p q
  | nec j _ h =>
    cases j with
    | flat => exact .nec () h
    | seg => exact .pc top_true

theorem downSeg {a : Form} (h : L a) : K (project .seg a) := by
  induction h with
  | pc t => exact .pc (t.project_taut _)
  | extra e =>
    cases e with
    | kd a b => exact .extra ⟨project .seg a,project .seg b,rfl⟩
    | inclusion a => exact .pc fun _ u => (u.arrow ..).mpr id
  | mp _ _ p q => exact .mp p q
  | nec j _ h => cases j <;> exact .nec () h

theorem flat_logic (a : Mono) : PL (embed .flat a) ↔ N a := by
  rw [joint_logic]
  exact ⟨fun h => retract .flat a ▸ downFlat h,upFlat⟩

theorem segmented_logic (a : Mono) : PL (embed .seg a) ↔ K a := by
  rw [joint_logic]
  exact ⟨fun h => retract .seg a ▸ downSeg h,upSeg⟩

theorem simultaneous (a b : Mono) :
    (N a ↔ Proves S (star (embed .flat a))) ∧
    (K b ↔ Proves S (star (embed .seg b))) :=
  ⟨(flat_logic a).symm.trans ((joint_logic _).trans (uniform _)),
    (segmented_logic b).symm.trans ((joint_logic _).trans (uniform _))⟩

end
end SIT.Modal

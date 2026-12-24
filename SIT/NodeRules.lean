import SIT.NodeType

/-! Local type preservation for every node and every positive certificate. -/
namespace SIT.NodeCert
open Form Semantics Scan Words MatrixScan
open Param (Model)
open Scan.Grammar (counts slots formTags)
variable {m : Model} {a b c : m.R.Word} {s : Mode}

theorem of_laws {P Q : Prop} (f : counts.form m a) (l : Laws a P Q)
    (p : s = .bounded → P) (q : s = .absent → Q) : Typed s m a :=
  ⟨f,fun e => l.bound_iff.mpr (p e),fun e => l.absent_iff.mpr (q e)⟩

theorem typed_zero (h : Named s m a) : Typed s m (m.R.word [.zero] ⋄ a) :=
  of_laws (counts.form_zero h.1) (Laws.zero h.1) (fun _ => trivial) h.2

theorem typed_neg (h : Typed s m a) : Typed s m (m.R.word [.neg] ⋄ a) :=
  of_laws (counts.form_neg h.1) h.1.scan.neg h.2.1 h.2.2

theorem typed_all (e : s ≠ .bounded) (h : Named s m a) (g : Typed s m b) :
    Typed s m (m.R.word [.all] ⋄ a ⋄ b) :=
  of_laws (counts.form_all h.1 g.1) (Laws.all h.1 g.1.scan) e
    (fun f => ⟨h.2 f,g.2.2 f⟩)

theorem typed_bd (h : Named s m a) (g : Named s m b) (k : Typed s m c)
    (ne : s = .bounded → a ≠ b) : Typed s m (m.R.word [.bd] ⋄ a ⋄ b ⋄ c) := by
  have l := Laws.bd h.1 g.1 k.1.scan
  change Laws (m.R.word [.bd] ⋄ (a ⋄ b) ⋄ c) _ _ at l
  rw [assoc] at l
  exact of_laws (counts.form_bd h.1 g.1 k.1) l (fun f => ⟨ne f,k.2.1 f⟩)
    (fun f => ⟨h.2 f,g.2 f,k.2.2 f⟩)

theorem typed_eq (h : Named s m a) (g : Named s m b) : Typed s m (m.R.word [.eq] ⋄ a ⋄ b) :=
  of_laws (counts.form_eq h.1 g.1) (Laws.eq h.1 g.1) (fun _ => trivial)
    (fun f => ⟨h.2 f,g.2 f⟩)

theorem typed_succ (h : Named s m a) (g : Named s m b) : Typed s m (m.R.word [.succ] ⋄ a ⋄ b) :=
  of_laws (counts.form_succ h.1 g.1) (Laws.succ h.1 g.1) (fun _ => trivial)
    (fun f => ⟨h.2 f,g.2 f⟩)

theorem typed_le (h : Named s m a) (g : Named s m b) : Typed s m (m.R.word [.le] ⋄ a ⋄ b) :=
  of_laws (counts.form_le h.1 g.1) (Laws.le h.1 g.1) (fun _ => trivial)
    (fun f => ⟨h.2 f,g.2 f⟩)

theorem typed_imp (h : Typed s m a) (g : Typed s m b) : Typed s m (m.R.word [.imp] ⋄ a ⋄ b) :=
  of_laws (counts.form_imp h.1 g.1) (Laws.imp h.1.scan g.1.scan)
    (fun f => ⟨h.2.1 f,g.2.1 f⟩) (fun f => ⟨h.2.2 f,g.2.2 f⟩)

theorem typed_iff (h : Typed s m a) (g : Typed s m b) : Typed s m (m.R.word [.iff] ⋄ a ⋄ b) :=
  of_laws (counts.form_iff_tag h.1 g.1) (Laws.iff h.1.scan g.1.scan)
    (fun f => ⟨h.2.1 f,g.2.1 f⟩) (fun f => ⟨h.2.2 f,g.2.2 f⟩)

theorem typed_add (h : Named s m a) (g : Named s m b) (k : Named s m c) :
    Typed s m (m.R.word [.add] ⋄ a ⋄ b ⋄ c) := by
  have l := Laws.add h.1 g.1 k.1
  change Laws (m.R.word [.add] ⋄ (a ⋄ b) ⋄ c) _ _ at l
  rw [assoc] at l
  exact of_laws (counts.form_add h.1 g.1 k.1) l (fun _ => trivial)
    (fun f => ⟨h.2 f,g.2 f,k.2 f⟩)

theorem typed_mul (h : Named s m a) (g : Named s m b) (k : Named s m c) :
    Typed s m (m.R.word [.mul] ⋄ a ⋄ b ⋄ c) := by
  have l := Laws.mul h.1 g.1 k.1
  change Laws (m.R.word [.mul] ⋄ (a ⋄ b) ⋄ c) _ _ at l
  rw [assoc] at l
  exact of_laws (counts.form_mul h.1 g.1 k.1) l (fun _ => trivial)
    (fun f => ⟨h.2 f,g.2 f,k.2 f⟩)
end SIT.NodeCert

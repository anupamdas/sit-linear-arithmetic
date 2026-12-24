import SIT.Internal
import SIT.Words

/-!
# Enumerating logical templates with auxiliary unary letters

This enumeration is used only externally, to schedule steps of a
Henkin construction. The object-theory formula and proof codes stay
unchanged. A letter is represented here by a tagged triple. The tag
for a bounded quantifier is distinct from that for a letter.
-/

namespace SIT.Aux

class Index (P : Type) where
  number : P → Nat
  inj : ∀ {i j}, number i = number j → i = j

instance : Index Nat := ⟨id,fun h => h⟩
instance (n : Nat) : Index (Fin n) := ⟨Fin.val,Fin.ext⟩
instance : Index Bool := ⟨Bool.toNat,by intro i j; cases i <;> cases j <;> decide⟩

variable {P : Type} [Index P]

def mark : Form P → Fm
  | .atom a => .atom a
  | .hole i x => .bd (Index.number i) x (.atom (.zero 0))
  | .imp a b => .imp (mark a) (mark b)
  | .iff a b => .iff (mark a) (mark b)
  | .neg a => .neg (mark a)
  | .all i a => .all i (mark a)
  | .bd i j a => .bd i j (.neg (mark a))

theorem mark_inj {a b : Form P} (e : mark a = mark b) : a = b := by
  induction a generalizing b with
  | atom r => cases b <;> simp_all [mark]
  | hole i x =>
    cases b <;> simp_all [mark]
    exact Index.inj e.1
  | imp _ _ ih ig | iff _ _ ih ig =>
    cases b <;> simp [mark] at e ⊢
    exact ⟨ih e.1,ig e.2⟩
  | neg _ ih =>
    cases b <;> simp [mark] at e ⊢
    exact ih e
  | all _ _ ih =>
    cases b <;> simp [mark] at e ⊢
    exact ⟨e.1,ih e.2⟩
  | bd _ _ _ ih =>
    cases b <;> simp [mark] at e ⊢
    exact ⟨e.1,e.2.1,ih e.2.2⟩

def code (a : Form P) := Words.code (mark a)

theorem code_inj {a b : Form P} (e : code a = code b) : a = b :=
  mark_inj (Words.code_inj e)

end SIT.Aux

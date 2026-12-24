import SIT.SchemaMap
import SIT.Marking

/-! Standard literal formulas are frames without holes. -/
namespace SIT.ModelSchema
open Semantics Words Printed MatrixScan Scan Marking
open Param (Model)
variable {m : Model} {f : m.R.Word → Prop} {F : m.R.Word → m.R.Word}

theorem Frame.atom (r : Atom) (n : Nat) :
    Frame f F n (m.R.word (atomWord r)) (m.R.word (atomWord r)) := by
  have h := RingOps.Word.var_name m.ind m.R
  cases r <;> rw [atomWord,cons_eq] <;> try simp only [append_eq]
  · exact .eq (h _) (h _)
  · exact .zero (h _)
  · exact .succ (h _) (h _)
  · exact .add (h _) (h _) (h _)
  · exact .mul (h _) (h _) (h _)
  · exact .le (h _) (h _)

theorem Frame.fixed (A : Fm) {n : Nat} (hn : height A ≤ n) :
    Frame f F n (m.R.word (word A)) (m.R.word (word A)) := by
  have h := RingOps.Word.var_name m.ind m.R
  induction A generalizing n with
  | atom r => exact Frame.atom r n
  | hole i => cases i
  | neg a ih =>
    cases n with
    | zero => simp [height] at hn
    | succ n =>
      rw [word,cons_eq]
      exact .neg (ih (Nat.le_of_succ_le_succ hn))
  | imp a b ih jh | iff a b ih jh =>
    cases n with
    | zero => simp [height] at hn
    | succ n =>
      simp only [height,Nat.succ_le_succ_iff,Nat.max_le] at hn
      rw [word,cons_eq,append_eq]
      first | exact .imp (ih hn.1) (jh hn.2) | exact .iff (ih hn.1) (jh hn.2)
  | all x a ih =>
    cases n with
    | zero => simp [height] at hn
    | succ n =>
      rw [word,cons_eq,append_eq]
      exact .all (h x) (ih (Nat.le_of_succ_le_succ hn))
  | bd x y a ih =>
    cases n with
    | zero => simp [height] at hn
    | succ n =>
      rw [word,cons_eq,append_eq,append_eq]
      exact .bd (h x) (h y) (ih (Nat.le_of_succ_le_succ hn))

/-- Formation rules for the fixed constructors, without induction over
the model's formula words. -/
structure Formation (f : m.R.Word → Prop) : Prop where
  eq : ∀ {x y}, x.isName → y.isName → f (eqW m x y)
  zero : ∀ {x}, x.isName → f (zeroW m x)
  succ : ∀ {x y}, x.isName → y.isName → f (succW m x y)
  add : ∀ {x y z}, x.isName → y.isName → z.isName → f (addW m x y z)
  mul : ∀ {x y z}, x.isName → y.isName → z.isName → f (mulW m x y z)
  le : ∀ {x y}, x.isName → y.isName → f (leW m x y)
  imp : ∀ {a b}, f a → f b → f (impW m a b)
  neg : ∀ {a}, f a → f (negW m a)
  iff : ∀ {a b}, f a → f b → f (iffW m a b)
  all : ∀ {x a}, x.isName → f a → f (allW m x a)
  bd : ∀ {x y a}, x.isName → y.isName → f a → f (bdW m x y a)

theorem Frame.source (g : Formation f) {n : Nat} {x y : m.R.Word} (h : Frame f F n x y) :
    f x := by
  induction h with
  | hole h => exact h
  | eq hx hy => exact g.eq hx hy
  | zero hx => exact g.zero hx
  | succ hx hy => exact g.succ hx hy
  | add hx hy hz => exact g.add hx hy hz
  | mul hx hy hz => exact g.mul hx hy hz
  | le hx hy => exact g.le hx hy
  | imp _ _ ih jh => exact g.imp ih jh
  | iff _ _ ih jh => exact g.iff ih jh
  | neg _ ih => exact g.neg ih
  | all hx _ ih => exact g.all hx ih
  | bd hx hy _ ih => exact g.bd hx hy ih

theorem Formation.literal (g : Formation f) (A : Fm) : f (m.R.word (word A)) :=
  (Frame.fixed (F := id) A (Nat.le_refl _)).source g

theorem Formation.ax (g : Formation f) {w : m.R.Word} (h : (syntaxTests m f).ax w) :
    f w := by
  have hp : Preserves f id := ⟨fun h => h,fun h => h⟩
  rcases hp.ax_frame h with ⟨_,hf,_⟩ | ⟨A,_,rfl⟩
  · exact hf.source g
  · exact g.literal A

end SIT.ModelSchema

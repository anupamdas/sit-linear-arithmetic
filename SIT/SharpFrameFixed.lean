import SIT.SharpFrameMap
import SIT.Marking

/-! Standard literal formulas are frames without holes, using HasWords. -/
namespace SIT.Sharp.Schema
open Semantics Words FragCheck.Pattern.Printed FragModal Marking

variable {T : Theory} {m : Model T} (hp : T.HasWords) {f : m.R.Word → Prop} {F : m.R.Word → m.R.Word}

private theorem cons_eq (d : Tok) (ts : List Tok) :
    m.R.word (d :: ts) = FragWord.Word.cat (m.laws hp) (m.R.word [d]) (m.R.word ts) :=
  FragWord.word_append m.R (m.laws hp) [d] ts

private theorem append_eq (s t : List Tok) :
    m.R.word (s ++ t) = FragWord.Word.cat (m.laws hp) (m.R.word s) (m.R.word t) :=
  FragWord.word_append m.R (m.laws hp) s t

theorem Frame.atom (r : Atom) (n : Nat) :
    Frame hp f F n (m.R.word (atomWord r)) (m.R.word (atomWord r)) := by
  have h := FragWord.Word.var_name (m.laws hp) m.R
  cases r <;> rw [atomWord,cons_eq hp] <;> try simp only [append_eq hp]
  · exact .eq (h _) (h _)
  · exact .zero (h _)
  · exact .succ (h _) (h _)
  · exact .add (h _) (h _) (h _)
  · exact .mul (h _) (h _) (h _)
  · exact .le (h _) (h _)

theorem Frame.fixed (A : Fm) {n : Nat} (hn : height A ≤ n) :
    Frame hp f F n (m.R.word (word A)) (m.R.word (word A)) := by
  have h := FragWord.Word.var_name (m.laws hp) m.R
  induction A generalizing n with
  | atom r => exact Frame.atom hp r n
  | hole i => cases i
  | neg a ih =>
    cases n with
    | zero => simp [height] at hn
    | succ n =>
      rw [word,cons_eq hp]
      exact .neg (ih (Nat.le_of_succ_le_succ hn))
  | imp a b ih jh | iff a b ih jh =>
    cases n with
    | zero => simp [height] at hn
    | succ n =>
      simp only [height,Nat.succ_le_succ_iff,Nat.max_le] at hn
      rw [word,cons_eq hp,append_eq hp]
      first | exact .imp (ih hn.1) (jh hn.2) | exact .iff (ih hn.1) (jh hn.2)
  | all x a ih =>
    cases n with
    | zero => simp [height] at hn
    | succ n =>
      rw [word,cons_eq hp,append_eq hp]
      exact .all (h x) (ih (Nat.le_of_succ_le_succ hn))
  | bd x y a ih =>
    cases n with
    | zero => simp [height] at hn
    | succ n =>
      rw [word,cons_eq hp,append_eq hp,append_eq hp]
      exact .bd (h x) (h y) (ih (Nat.le_of_succ_le_succ hn))

/-- Formation rules for the fixed constructors, without induction over
the model's formula words. -/
structure Formation (hp : T.HasWords) (f : m.R.Word → Prop) : Prop where
  eq : ∀ {x y}, x.isName → y.isName → f (eqW hp m x y)
  zero : ∀ {x}, x.isName → f (zeroW hp m x)
  succ : ∀ {x y}, x.isName → y.isName → f (succW hp m x y)
  add : ∀ {x y z}, x.isName → y.isName → z.isName → f (addW hp m x y z)
  mul : ∀ {x y z}, x.isName → y.isName → z.isName → f (mulW hp m x y z)
  le : ∀ {x y}, x.isName → y.isName → f (leW hp m x y)
  imp : ∀ {a b}, f a → f b → f (impW hp m a b)
  neg : ∀ {a}, f a → f (negW hp m a)
  iff : ∀ {a b}, f a → f b → f (iffW hp m a b)
  all : ∀ {x a}, x.isName → f a → f (allW hp m x a)
  bd : ∀ {x y a}, x.isName → y.isName → f a → f (bdW hp m x y a)

variable {hp}

theorem Frame.source (g : Formation hp f) {n : Nat} {x y : m.R.Word} (h : Frame hp f F n x y) :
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

theorem Formation.literal (g : Formation hp f) (A : Fm) : f (m.R.word (word A)) :=
  (Frame.fixed hp (F := id) A (Nat.le_refl _)).source g

theorem Formation.ax {q : m.R.Word → Prop} (g : Formation hp f) {w : m.R.Word} (h : (syntaxTests m f q).ax hp w) :
    f w := by
  have pr : Preserves f q id := ⟨fun h => h,fun h => h⟩
  rcases pr.ax_frame hp h with ⟨_,hf,_⟩ | ⟨A,_,rfl⟩
  · exact hf.source g
  · exact g.literal A

end SIT.Sharp.Schema

import SIT.SharpNameGraph
import SIT.SharpLiteral

/-!
# The finite literal derivations for all name-grid branches

Each list is fixed before the model or any argument is given. The
printed antecedents may occur anywhere in the available ordinary proof.
-/
namespace SIT.Sharp.Names
open FragName.Templates FragModal Semantics Words Form
open Syntax (Works block printed Good labels)
noncomputable section
variable {m : World} {W : List Nat} {q x y : m.R.Word} {z b c : Bool}

structure Programs (W : List Nat) where
  first : List F
  digit : Bool → Bool → List F
  flags : Bool → List F
  unequal : Bool → Bool → List F
  equal : Bool → List F
  first_ok : Works [] (initial W).embed first
  digit_ok : ∀ z b, Works [certified W false z] (advanced W z b) (digit z b)
  flags_ok : ∀ z, Works [certified W false z,certified W true (!z)] (different W) (flags z)
  unequal_ok : ∀ b c, b≠c → Works [] (disjoint W b c) (unequal b c)
  equal_ok : ∀ b, Works [different W] (disjoint W b b) (equal b)

theorem fixed {A : Fm} (h : T0.Proves A) :
    ∃ ds : List F, Works [] A.embed ds := by
  obtain ⟨xs,t⟩ := FragCalc.stable_template (FragCalc.embed_proof (P:=Bool) h) 0
  have e := t xs (fun _ hx _ => hx)
  rw [subst_embed] at e
  exact Syntax.literal e

theorem programs (hw : 0 ∉ W) (lib : Library T0 W) : Nonempty (Programs W) := by
  have f := fixed (NameProof.initial_proof hw)
  have a (z b) := Syntax.literal (ps:=[certified W false z]) (A:=advanced W z b) (lib.1 z b)
  have s (z) := Syntax.literal (ps:=[certified W false z,certified W true (!z)])
    (A:=different W) (lib.2.1 z)
  have u (b c) : ∃ ds, b ≠ c → Works [] (disjoint W b c) ds := by
    by_cases h : b=c
    · exact ⟨[],fun ne => False.elim (ne h)⟩
    obtain ⟨ds,hd⟩ := Syntax.literal (ps:=[]) (A:=disjoint W b c) (lib.2.2.1 b c h)
    exact ⟨ds,fun _ => hd⟩
  have e (b) := Syntax.literal (ps:=[different W]) (A:=disjoint W b b) (lib.2.2.2 b)
  exact ⟨⟨Classical.choose f,fun z b => Classical.choose (a z b),
    fun z => Classical.choose (s z),fun b c => Classical.choose (u b c),
    fun b => Classical.choose (e b),Classical.choose_spec f,
    fun z b => Classical.choose_spec (a z b),fun z => Classical.choose_spec (s z),
    fun b c => Classical.choose_spec (u b c),fun b => Classical.choose_spec (e b)⟩⟩

theorem ready :
    ∃ xs : List Nat, ∀ W, 0 ∉ W → (∀ i ∈ xs, i ≠ 0 → i ∈ W) → Nonempty (Programs W) := by
  obtain ⟨xs,e⟩ := NameProof.library
  exact ⟨xs,fun _ h g => programs h (e _ h g)⟩

def args (x y : m.R.Word) (b : Bool) := if b then y else x

def certificate (z : Bool) (x : m.R.Word) :=
  printed (fun _ : Bool => x) (cert z (arg (.hole false 0)))

def separated (x y : m.R.Word) :=
  printed (args x y) (apart (arg (.hole false 0)) (arg (.hole true 0)))

private theorem print_cert (f : Bool → m.R.Word) (z : Bool) (A : F) :
    printed f (cert z (arg A)) = certificate z (printed f A) := by
  cases z <;> simp [certificate,printed,cert,zeroTest,conj,ex,arg,Logic.atVar,fol,
    Model.print,Model.print_embed,Form.eq]

theorem print_certified (W : List Nat) (f : Bool → m.R.Word) (j z : Bool) :
    printed f (certified W j z) = certificate z (wrappedWord W (f j)) := by
  rw [certified,print_cert,print_prev]

theorem print_advanced (W : List Nat) (f : Bool → m.R.Word) (z b : Bool) :
    printed f (advanced W z b) =
      certificate (z && !b) (wrappedWord W (nextWord W b (f false))) := by
  rw [advanced,print_cert,print_body]

private theorem print_apart (f : Bool → m.R.Word) (A B : F) :
    printed f (apart (arg A) (arg B)) = separated (printed f A) (printed f B) := rfl

theorem print_different (W : List Nat) (x y : m.R.Word) :
    printed (args x y) (different W) =
      separated (wrappedWord W x) (wrappedWord W y) := by
  rw [different,print_apart,print_prev,print_prev]
  rfl

theorem print_disjoint (W : List Nat) (x y : m.R.Word) (b c : Bool) :
    printed (args x y) (disjoint W b c) =
      separated (wrappedWord W (nextWord W b x)) (wrappedWord W (nextWord W c y)) := by
  rw [disjoint,print_apart,print_body,print_body]
  rfl

theorem print_initial (W : List Nat) (m : World) :
    certificate true (wrappedWord W (m.R.word (word initialBody))) =
      m.R.word (word (initial W)) := by
  have e : wrappedWord W (m.R.word (word initialBody)) = m.R.word (word (FragName.Templates.base W)) := by
    rw [FragName.Templates.base,word_wrap]
    exact (FragWord.word_append m.R m.ind _ _).symm
  rw [e]
  have cons (t : Tok) (A : Fm) :
      m.R.word (t :: word A) = m.R.word [t] ⋄ m.R.word (word A) :=
    FragWord.word_append m.R m.ind [t] _
  have neg (A : Fm) : m.R.word (word A.neg) = m.R.word [.neg] ⋄ m.R.word (word A) := cons ..
  have all (i : Nat) (A : Fm) : m.R.word (word (A.all i)) =
      m.R.word [.all] ⋄ m.R.word (varWord i) ⋄ m.R.word (word A) := by
    exact (FragWord.word_append m.R m.ind [.all] (varWord i ++ word A)).trans
      (congrArg (join (m.R.word [.all])) (FragWord.word_append m.R m.ind _ _))
  have imp (A B : Fm) : m.R.word (word (A.imp B)) =
      m.R.word [.imp] ⋄ m.R.word (word A) ⋄ m.R.word (word B) := by
    exact (FragWord.word_append m.R m.ind [.imp] (word A ++ word B)).trans
      (congrArg (join (m.R.word [.imp])) (FragWord.word_append m.R m.ind _ _))
  simp only [certificate,printed,cert,zeroTest,initial,ex,conj,arg,Logic.atVar,atArg,fol,Model.print,
    Model.print_embed,if_neg (by decide : 2 ≠ 0),if_true,neg,imp,all]
  rfl

end
end SIT.Sharp.Names

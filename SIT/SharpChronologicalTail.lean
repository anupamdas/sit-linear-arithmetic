import SIT.SharpChronologicalLinear
import SIT.SharpBinaryPrint
import SIT.SharpNodeTruth

/-!
# Fixed terminal block and its cost

The script for the chronological pass need only reach the lift of
the final formula. The very same list of tokens is then sufficient
for the final implication in every model. Its cost and that of the
single final MP are absorbed into a standard rate.
-/
namespace SIT.Sharp.Chronological
open FragModal FragDef Semantics Words Grammar Ordinary
variable {m : World} {a b p q : m.R.Word} {k : Nat} {A : Fm} {W : List Nat}

theorem fixed_proof (h : T0.Proves A) :
    ∃ ts : List Tok, ∀ m : World, m.stream.accept (L m) (m.R.word ts) (m.R.word (word A)) := by
  obtain ⟨p,hp⟩ := (FragPositive.check_iff A).mp h
  obtain ⟨r,B,rfl,_⟩ := FragCheck.checkCode_iff.mp hp
  refine ⟨proofWord (r ++ [B]),?_⟩
  intro m
  obtain ⟨u,e,hu⟩ := (ordinary.at_formula m _ A).mp ((Syntax.standard m _ _).mpr hp)
  exact FragWord.Word.code_inj m.ind (e.trans (m.R.word_code _).symm) ▸ hu

theorem lift_literal (m : World) (E : Fm) :
    Binary.lifted (m.R.word (word E)) =
    m.R.word (word (UniformB.star checker E)) := by
  unfold Binary.lifted Syntax.printed
  rw [Replay.liftPattern,Model.print,Model.print,Model.print,Model.print_embed]
  simp only [UniformB.star,word]
  change _ = m.R.word ([.all] ++ (varWord 0 ++ ([.imp] ++ (word E ++ word
    (UniformB.provAt checker)))))
  simp only [FragWord.word_append m.R m.ind]
  rfl

theorem tail (hw : 0 ∉ W) (A : Fm) :
    ∃ ts : List Tok, ∀ m : World, m.stream.accept (L m) (m.R.word ts)
      (arrow (Binary.lifted (m.R.word (word (Node.desc W A)))) (m.R.word (word (boxed A)))) := by
  obtain ⟨ts,h⟩ := fixed_proof (Node.last_imp hw checker A)
  refine ⟨ts,?_⟩
  intro m
  rw [lift_literal]
  have e := h m
  rw [word,MatrixScan.cons_eq,MatrixScan.append_eq] at e
  exact e

/-- Before the last fixed implication, only output length and the literal
description of the final line are needed beyond the local hypotheses. -/
def Script (p : m.R.Word) (A : Fm) (W : List Nat) (k : Nat) :=
  ∃ (Γ : Ctx m.D) (σ : Val m.D) (x : Γ.X), Γ.sat σ x ∧
    ∃ (f : Map m) (out : m.R.Word) (loc : m.R.Word → m.R.Word → Prop)
      (mid : m.R.Word → m.R.Word → m.R.Word → Prop),
      Reads m Γ (fun _ => p) (fun _ => f) ∧ Located m Γ (fun _ => loc) ∧
      Blocks p out f loc mid ∧ Checkpoint out (loc m.stream.empty) ∧
      f (m.R.word (word A)) = Binary.lifted (m.R.word (word (Node.desc W A))) ∧
      m.O.le (m.h.size out) (m.O.mul (m.R.emb k) (m.O.len p.code))

theorem add_constant {n : m.D} (le : m.O.le n (m.O.mul (m.R.emb k) (m.O.len p.code)))
    (d : Nat) : m.O.le (m.O.add n (m.R.emb d))
      (m.O.mul (m.R.emb (k+d)) (m.O.len p.code)) := by
  have pos : m.O.le m.O.one (m.O.len p.code) := by
    change m.M.le m.O.one (m.h.lenOps.len p.code)
    rw [(size_jump p).code_len p,m.h.add_eq,m.h.emb_one,m.h.discrete.add_comm]
    exact le_add m.h _ _
  have h := mul_l m.h (m.R.emb d) pos
  rw [m.h.discrete.mul_one] at h
  rw [← m.h.mul_eq,← m.R.add_emb,m.R.add_mul,m.h.add_eq,m.h.mul_eq,m.h.mul_eq]
  exact m.h.discrete.trans (add_r m.h le _) (add_l m.h _ h)

def Scripts (A : Fm) (W : List Nat) (k : Nat) :=
  ∀ (m : World) (p : m.R.Word), m.stream.accept (L m) p (m.R.word (word A)) → Script p A W k

theorem plans_of_scripts (hw : 0 ∉ W) (h : Scripts A W k) : ∃ c, Plans A c := by
  obtain ⟨ts,ht⟩ := tail hw A
  refine ⟨k + ts.length + (word (boxed A)).length + 1,?_⟩
  intro m p hp
  obtain ⟨Γ,σ,x,hx,f,out,loc,mid,readable,cut,blocks,start,last,budget⟩ := h m p hp
  refine ⟨Γ,σ,x,hx,f,out,m.R.word ts,loc,mid,readable,cut,blocks,start,tallies.form_word _,?_,?_⟩
  · rw [last]
    exact ht m
  · have e := add_constant (add_constant (add_constant budget ts.length) (word (boxed A)).length) 1
    rw [size_word,size_word]
    rw [m.h.emb_one] at e
    exact e

theorem linear_of_scripts (hw : 0 ∉ W) (h : Scripts A W k) : ∃ d, Linear A d := by
  obtain ⟨c,hc⟩ := plans_of_scripts hw h
  exact ⟨_,linear hc⟩

theorem sit_of_scripts (hw : 0 ∉ W) (h : Scripts fixed W k) : T0.Proves goal := by
  obtain ⟨_,e⟩ := linear_of_scripts hw h
  exact sit_of_linear e

end SIT.Sharp.Chronological

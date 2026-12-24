import SIT.FragCheckIntro
import SIT.FragTypedChild
import SIT.FragModalProvAt

/-!
# Uniform presentations of the fixed substitution-free Hilbert schemes

The shape and side tests of the original AxiomFrame development are
reused here. A single finite list of patterns works with every allowed
matrix test and finite base, and with arbitrary internal words.
-/
namespace SIT.FragAxiom
open FragCheck.Pattern Words
noncomputable section

structure Model where
  T : FragModal.Theory
  base : FragModal.Model T
  pos : T.Positive
  syntaxTest : Syntax base

abbrev Model.R (m : Model) := m.base.R
abbrev tests (m : Model) := m.syntaxTest

inductive Term where
  | name (i : Nat)
  | arg (i : Nat)
  | matrix
  | lit (i : Nat)
  | one (d : Tok) (a : Term)
  | two (d : Tok) (a b : Term)
  | three (d : Tok) (a b c : Term)
  deriving DecidableEq

abbrev F := Form Term
abbrev Env (m : Model) := Term → m.R.Word

namespace Term
variable {m : Model}
local infixr:70 " ⋄ " => FragWord.Word.cat (m.base.weak m.pos)

def eval (ρ : Env m) : Term → m.R.Word
  | lit i => m.R.word (varWord i)
  | one d a => m.R.word [d] ⋄ eval ρ a
  | two d a b => m.R.word [d] ⋄ eval ρ a ⋄ eval ρ b
  | three d a b c => m.R.word [d] ⋄ (eval ρ a ⋄ eval ρ b) ⋄ eval ρ c
  | t => ρ t

def checks (ρ : Env m) : Term → Prop
  | name i => (tests m).name (ρ (.name i))
  | arg i => (tests m).form (ρ (.arg i))
  | matrix => (tests m).matrix (ρ .matrix)
  | lit _ => True
  | one _ a => checks ρ a
  | two _ a b => checks ρ a ∧ checks ρ b
  | three _ a b c => checks ρ a ∧ checks ρ b ∧ checks ρ c

open FragScan.Grammar (slots formTags)
def flag : Term → Bool
  | name _ | lit _ => false
  | _ => true

def level : Term → Nat
  | one _ a => a.level + 1
  | two _ a b => max a.level b.level + 1
  | three _ a b c => max a.level (max b.level c.level) + 1
  | _ => 0

def subs : Term → List Term
  | one d a => one d a :: a.subs
  | two d a b => two d a b :: (a.subs ++ b.subs)
  | three d a b c => three d a b c :: (a.subs ++ b.subs ++ c.subs)
  | t => [t]

def valid : Term → Bool
  | lit i => decide (i ≤ 1)
  | one d a => decide (d ∈ formTags ∧ slots d = [a.flag]) && a.valid
  | two d a b => decide (d ∈ formTags ∧ slots d = [a.flag,b.flag]) && a.valid && b.valid
  | three d a b c =>
    decide (d ∈ formTags ∧ slots d = [a.flag,b.flag,c.flag]) && a.valid && b.valid && c.valid
  | _ => true

end Term

structure Scheme where
  root : Term
  ne : List (Nat × Nat)

def Scheme.sep {m : Model} (s : Scheme) (ρ : Env m) :=
  ∀ p ∈ s.ne, ρ (.name p.1) ≠ ρ (.name p.2)

def Scheme.good (s : Scheme) :=
  s.root.valid ∧ s.root.flag ∧ s.root.level ≤ 9 ∧
    (∀ p ∈ s.ne, Term.name p.1 ∈ s.root.subs ∧ Term.name p.2 ∈ s.root.subs) ∧
    ∀ {m : Model} (ρ : Env m), s.root.checks ρ → s.sep ρ → (tests m).ax m.pos (s.root.eval ρ)


open ModelSchema
private def coversQuery (q : Query) :=
  ∃ schemes : List Scheme, (∀ s ∈ schemes, s.good) ∧
    ∀ {m : Model} {a : m.R.Word}, FragCheck.Pattern.run m.pos (tests m) a (fun _ => m.R.word []) q →
      (∃ B ∈ m.T.axioms, a = m.R.word (word B)) ∨
      ∃ s ∈ schemes, ∃ ρ : Env m, s.root.checks ρ ∧ s.sep ρ ∧ s.root.eval ρ = a

private theorem combine {q r : Query} (h : coversQuery q) (g : coversQuery r) :
    coversQuery (.either q r) := by
  obtain ⟨xs,goodX,coverX⟩ := h
  obtain ⟨ys,goodY,coverY⟩ := g
  refine ⟨xs ++ ys,?_,?_⟩
  · intro s hs
    rcases List.mem_append.mp hs with h|h
    · exact goodX s h
    · exact goodY s h
  intro m a ha
  rcases ha with h|h
  · rcases coverX h with h|⟨s,hs,hs'⟩
    · exact .inl h
    exact .inr ⟨s,List.mem_append_left _ hs,hs'⟩
  · rcases coverY h with h|⟨s,hs,hs'⟩
    · exact .inl h
    exact .inr ⟨s,List.mem_append_right _ hs,hs'⟩

private theorem single {q : Query} (s : Scheme) (good : s.good)
    (cover : ∀ {m : Model} {a : m.R.Word}, FragCheck.Pattern.run m.pos (tests m) a (fun _ => m.R.word []) q →
      ∃ ρ : Env m, s.root.checks ρ ∧ s.sep ρ ∧ s.root.eval ρ = a) :
    coversQuery q := by
  refine ⟨[s],by simp [good],?_⟩
  intro m a h
  exact .inr ⟨s,by simp,cover h⟩

private theorem basic : coversQuery .basic := by
  refine ⟨[],by simp,?_⟩
  rintro m a ⟨B,hB,h⟩
  exact .inl ⟨B,hB,h.symm⟩

private def env {m : Model} (ρ : Nat → m.R.Word) : Env m
  | .name i | .arg i => ρ i
  | _ => ρ 0

private def frame_k : Scheme :=
  ⟨(.two .imp (.arg 1) (.two .imp (.arg 0) (.arg 1))),[]⟩

private theorem case_k : coversQuery kCase := by
  refine single frame_k ⟨by decide,rfl,by decide,?_,?_⟩ ?_
  · simp only [frame_k,List.forall_mem_cons,List.forall_mem_nil]
    decide
  · intro m ρ h _
    exact (tests m).ax_k m.pos h.1 h.2.1
  · rintro m a ⟨A,_,hA,B,_,hB,he⟩
    refine ⟨env (extend (extend (fun _ => m.R.word []) A) B),
      ⟨hA,⟨hB,hA⟩⟩,?_,he⟩
    simp only [Scheme.sep,frame_k,List.forall_mem_cons,List.forall_mem_nil]
    exact by simp

private def frame_s : Scheme :=
  ⟨(.two .imp (.two .imp (.arg 2) (.two .imp (.arg 1) (.arg 0))) (.two .imp (.two .imp (.arg 2) (.arg 1)) (.two .imp (.arg 2) (.arg 0)))),[]⟩

private theorem case_s : coversQuery sCase := by
  refine single frame_s ⟨by decide,rfl,by decide,?_,?_⟩ ?_
  · simp only [frame_s,List.forall_mem_cons,List.forall_mem_nil]
    decide
  · intro m ρ h _
    exact (tests m).ax_s m.pos h.1.1 h.1.2.1 h.1.2.2
  · rintro m a ⟨A,_,hA,B,_,hB,C,_,hC,he⟩
    refine ⟨env (extend (extend (extend (fun _ => m.R.word []) A) B) C),
      ⟨⟨hA,⟨hB,hC⟩⟩,⟨⟨hA,hB⟩,⟨hA,hC⟩⟩⟩,?_,he⟩
    simp only [Scheme.sep,frame_s,List.forall_mem_cons,List.forall_mem_nil]
    exact by simp

private def frame_cl : Scheme :=
  ⟨(.two .imp (.two .imp (.one .neg (.arg 1)) (.one .neg (.arg 0))) (.two .imp (.arg 0) (.arg 1))),[]⟩

private theorem case_cl : coversQuery clCase := by
  refine single frame_cl ⟨by decide,rfl,by decide,?_,?_⟩ ?_
  · simp only [frame_cl,List.forall_mem_cons,List.forall_mem_nil]
    decide
  · intro m ρ h _
    exact (tests m).ax_cl m.pos h.1.1 h.1.2
  · rintro m a ⟨A,_,hA,B,_,hB,he⟩
    refine ⟨env (extend (extend (fun _ => m.R.word []) A) B),
      ⟨⟨hA,hB⟩,⟨hB,hA⟩⟩,?_,he⟩
    simp only [Scheme.sep,frame_cl,List.forall_mem_cons,List.forall_mem_nil]
    exact by simp

private def frame_iL : Scheme :=
  ⟨(.two .imp (.two .iff (.arg 1) (.arg 0)) (.two .imp (.arg 1) (.arg 0))),[]⟩

private theorem case_iL : coversQuery iLCase := by
  refine single frame_iL ⟨by decide,rfl,by decide,?_,?_⟩ ?_
  · simp only [frame_iL,List.forall_mem_cons,List.forall_mem_nil]
    decide
  · intro m ρ h _
    exact (tests m).ax_iL m.pos h.1.1 h.1.2
  · rintro m a ⟨A,_,hA,B,_,hB,he⟩
    refine ⟨env (extend (extend (fun _ => m.R.word []) A) B),
      ⟨⟨hA,hB⟩,⟨hA,hB⟩⟩,?_,he⟩
    simp only [Scheme.sep,frame_iL,List.forall_mem_cons,List.forall_mem_nil]
    exact by simp

private def frame_iR : Scheme :=
  ⟨(.two .imp (.two .iff (.arg 1) (.arg 0)) (.two .imp (.arg 0) (.arg 1))),[]⟩

private theorem case_iR : coversQuery iRCase := by
  refine single frame_iR ⟨by decide,rfl,by decide,?_,?_⟩ ?_
  · simp only [frame_iR,List.forall_mem_cons,List.forall_mem_nil]
    decide
  · intro m ρ h _
    exact (tests m).ax_iR m.pos h.1.1 h.1.2
  · rintro m a ⟨A,_,hA,B,_,hB,he⟩
    refine ⟨env (extend (extend (fun _ => m.R.word []) A) B),
      ⟨⟨hA,hB⟩,⟨hB,hA⟩⟩,?_,he⟩
    simp only [Scheme.sep,frame_iR,List.forall_mem_cons,List.forall_mem_nil]
    exact by simp

private def frame_iI : Scheme :=
  ⟨(.two .imp (.two .imp (.arg 1) (.arg 0)) (.two .imp (.two .imp (.arg 0) (.arg 1)) (.two .iff (.arg 1) (.arg 0)))),[]⟩

private theorem case_iI : coversQuery iICase := by
  refine single frame_iI ⟨by decide,rfl,by decide,?_,?_⟩ ?_
  · simp only [frame_iI,List.forall_mem_cons,List.forall_mem_nil]
    decide
  · intro m ρ h _
    exact (tests m).ax_iI m.pos h.1.1 h.1.2
  · rintro m a ⟨A,_,hA,B,_,hB,he⟩
    refine ⟨env (extend (extend (fun _ => m.R.word []) A) B),
      ⟨⟨hA,hB⟩,⟨⟨hB,hA⟩,⟨hA,hB⟩⟩⟩,?_,he⟩
    simp only [Scheme.sep,frame_iI,List.forall_mem_cons,List.forall_mem_nil]
    exact by simp

private theorem group_propositional : coversQuery propositional :=
  (combine case_k (combine case_s (combine case_cl (combine case_iL (combine case_iR case_iI)))))

private def frame_dist : Scheme :=
  ⟨(.two .imp (.two .all (.name 2) (.two .imp (.arg 1) (.arg 0))) (.two .imp (.two .all (.name 2) (.arg 1)) (.two .all (.name 2) (.arg 0)))),[]⟩

private theorem case_dist : coversQuery distCase := by
  refine single frame_dist ⟨by decide,rfl,by decide,?_,?_⟩ ?_
  · simp only [frame_dist,List.forall_mem_cons,List.forall_mem_nil]
    decide
  · intro m ρ h _
    exact (tests m).ax_dist m.pos h.1.1 h.1.2.1 h.1.2.2
  · rintro m a ⟨x,_,hx,A,_,hA,B,_,hB,he⟩
    refine ⟨env (extend (extend (extend (fun _ => m.R.word []) x) A) B),
      ⟨⟨hx,⟨hA,hB⟩⟩,⟨⟨hx,hA⟩,⟨hx,hB⟩⟩⟩,?_,he⟩
    simp only [Scheme.sep,frame_dist,List.forall_mem_cons,List.forall_mem_nil]
    exact by simp

private def frame_t : Scheme :=
  ⟨(.two .imp (.two .all (.name 1) (.arg 0)) (.arg 0)),[]⟩

private theorem case_t : coversQuery tCase := by
  refine single frame_t ⟨by decide,rfl,by decide,?_,?_⟩ ?_
  · simp only [frame_t,List.forall_mem_cons,List.forall_mem_nil]
    decide
  · intro m ρ h _
    exact (tests m).ax_t m.pos h.1.1 h.1.2
  · rintro m a ⟨x,_,hx,A,_,hA,he⟩
    refine ⟨env (extend (extend (fun _ => m.R.word []) x) A),
      ⟨⟨hx,hA⟩,hA⟩,?_,he⟩
    simp only [Scheme.sep,frame_t,List.forall_mem_cons,List.forall_mem_nil]
    exact by simp

private def frame_four : Scheme :=
  ⟨(.two .imp (.two .all (.name 1) (.arg 0)) (.two .all (.name 1) (.two .all (.name 1) (.arg 0)))),[]⟩

private theorem case_four : coversQuery fourCase := by
  refine single frame_four ⟨by decide,rfl,by decide,?_,?_⟩ ?_
  · simp only [frame_four,List.forall_mem_cons,List.forall_mem_nil]
    decide
  · intro m ρ h _
    exact (tests m).ax_four m.pos h.1.1 h.1.2
  · rintro m a ⟨x,_,hx,A,_,hA,he⟩
    refine ⟨env (extend (extend (fun _ => m.R.word []) x) A),
      ⟨⟨hx,hA⟩,⟨hx,⟨hx,hA⟩⟩⟩,?_,he⟩
    simp only [Scheme.sep,frame_four,List.forall_mem_cons,List.forall_mem_nil]
    exact by simp

private def frame_comm : Scheme :=
  ⟨(.two .imp (.two .all (.name 2) (.two .all (.name 1) (.arg 0))) (.two .all (.name 1) (.two .all (.name 2) (.arg 0)))),[]⟩

private theorem case_comm : coversQuery commCase := by
  refine single frame_comm ⟨by decide,rfl,by decide,?_,?_⟩ ?_
  · simp only [frame_comm,List.forall_mem_cons,List.forall_mem_nil]
    decide
  · intro m ρ h _
    exact (tests m).ax_comm m.pos h.1.1 h.1.2.1 h.1.2.2
  · rintro m a ⟨x,_,hx,y,_,hy,A,_,hA,he⟩
    refine ⟨env (extend (extend (extend (fun _ => m.R.word []) x) y) A),
      ⟨⟨hx,⟨hy,hA⟩⟩,⟨hy,⟨hx,hA⟩⟩⟩,?_,he⟩
    simp only [Scheme.sep,frame_comm,List.forall_mem_cons,List.forall_mem_nil]
    exact by simp

private def frame_five : Scheme :=
  ⟨(.two .imp (.one .neg (.two .all (.name 1) (.arg 0))) (.two .all (.name 1) (.one .neg (.two .all (.name 1) (.arg 0))))),[]⟩

private theorem case_five : coversQuery fiveCase := by
  refine single frame_five ⟨by decide,rfl,by decide,?_,?_⟩ ?_
  · simp only [frame_five,List.forall_mem_cons,List.forall_mem_nil]
    decide
  · intro m ρ h _
    exact (tests m).ax_five m.pos h.1.1 h.1.2
  · rintro m a ⟨x,_,hx,A,_,hA,he⟩
    refine ⟨env (extend (extend (fun _ => m.R.word []) x) A),
      ⟨⟨hx,hA⟩,⟨hx,⟨hx,hA⟩⟩⟩,?_,he⟩
    simp only [Scheme.sep,frame_five,List.forall_mem_cons,List.forall_mem_nil]
    exact by simp

private theorem group_quantifier : coversQuery quantifier :=
  (combine case_dist (combine case_t (combine case_four (combine case_comm case_five))))

private def frame_eqRefl : Scheme :=
  ⟨(.two .eq (.name 0) (.name 0)),[]⟩

private theorem case_eqRefl : coversQuery eqReflCase := by
  refine single frame_eqRefl ⟨by decide,rfl,by decide,?_,?_⟩ ?_
  · simp only [frame_eqRefl,List.forall_mem_cons,List.forall_mem_nil]
    decide
  · intro m ρ h _
    exact (tests m).ax_eqRefl m.pos h.1
  · rintro m a ⟨x,_,hx,he⟩
    refine ⟨env (extend (fun _ => m.R.word []) x),
      ⟨hx,hx⟩,?_,he⟩
    simp only [Scheme.sep,frame_eqRefl,List.forall_mem_cons,List.forall_mem_nil]
    exact by simp

private def frame_eqSymm : Scheme :=
  ⟨(.two .imp (.two .eq (.name 1) (.name 0)) (.two .eq (.name 0) (.name 1))),[]⟩

private theorem case_eqSymm : coversQuery eqSymmCase := by
  refine single frame_eqSymm ⟨by decide,rfl,by decide,?_,?_⟩ ?_
  · simp only [frame_eqSymm,List.forall_mem_cons,List.forall_mem_nil]
    decide
  · intro m ρ h _
    exact (tests m).ax_eqSymm m.pos h.1.1 h.1.2
  · rintro m a ⟨x,_,hx,y,_,hy,he⟩
    refine ⟨env (extend (extend (fun _ => m.R.word []) x) y),
      ⟨⟨hx,hy⟩,⟨hy,hx⟩⟩,?_,he⟩
    simp only [Scheme.sep,frame_eqSymm,List.forall_mem_cons,List.forall_mem_nil]
    exact by simp

private def frame_eqTrans : Scheme :=
  ⟨(.two .imp (.two .eq (.name 2) (.name 1)) (.two .imp (.two .eq (.name 1) (.name 0)) (.two .eq (.name 2) (.name 0)))),[]⟩

private theorem case_eqTrans : coversQuery eqTransCase := by
  refine single frame_eqTrans ⟨by decide,rfl,by decide,?_,?_⟩ ?_
  · simp only [frame_eqTrans,List.forall_mem_cons,List.forall_mem_nil]
    decide
  · intro m ρ h _
    exact (tests m).ax_eqTrans m.pos h.1.1 h.1.2 h.2.1.2
  · rintro m a ⟨x,_,hx,y,_,hy,z,_,hz,he⟩
    refine ⟨env (extend (extend (extend (fun _ => m.R.word []) x) y) z),
      ⟨⟨hx,hy⟩,⟨⟨hy,hz⟩,⟨hx,hz⟩⟩⟩,?_,he⟩
    simp only [Scheme.sep,frame_eqTrans,List.forall_mem_cons,List.forall_mem_nil]
    exact by simp

private def frame_den : Scheme :=
  ⟨(.one .neg (.two .all (.name 1) (.one .neg (.two .eq (.name 1) (.name 0))))),[(1,0)]⟩

private theorem case_den : coversQuery denCase := by
  refine single frame_den ⟨by decide,rfl,by decide,?_,?_⟩ ?_
  · simp only [frame_den,List.forall_mem_cons,List.forall_mem_nil]
    decide
  · intro m ρ h sep
    exact (tests m).ax_den m.pos h.1 h.2.2
      (sep (1,0) (by simp [frame_den]))
  · rintro m a ⟨x,_,hx,y,_,hy,hxy,he⟩
    refine ⟨env (extend (extend (fun _ => m.R.word []) x) y),
      ⟨hx,⟨hx,hy⟩⟩,?_,he⟩
    simp only [Scheme.sep,frame_den,List.forall_mem_cons,List.forall_mem_nil]
    exact ⟨hxy,by simp⟩

private def frame_ax12 : Scheme :=
  ⟨(.two .imp (.two .eq (.name 2) (.name 1)) (.two .imp (.two .all (.name 1) (.arg 0)) (.two .all (.name 2) (.two .imp (.two .eq (.name 2) (.name 1)) (.arg 0))))),[]⟩

private theorem case_ax12 : coversQuery ax12Case := by
  refine single frame_ax12 ⟨by decide,rfl,by decide,?_,?_⟩ ?_
  · simp only [frame_ax12,List.forall_mem_cons,List.forall_mem_nil]
    decide
  · intro m ρ h _
    exact (tests m).ax_ax12 m.pos h.1.1 h.1.2 h.2.1.2
  · rintro m a ⟨x,_,hx,y,_,hy,A,_,hA,he⟩
    refine ⟨env (extend (extend (extend (fun _ => m.R.word []) x) y) A),
      ⟨⟨hx,hy⟩,⟨⟨hy,hA⟩,⟨hx,⟨⟨hx,hy⟩,hA⟩⟩⟩⟩,?_,he⟩
    simp only [Scheme.sep,frame_ax12,List.forall_mem_cons,List.forall_mem_nil]
    exact by simp

private def frame_bd : Scheme :=
  ⟨(.two .iff (.three .bd (.name 2) (.name 1) (.arg 0)) (.two .all (.name 2) (.two .imp (.two .le (.name 2) (.name 1)) (.arg 0)))),[(2,1)]⟩

private theorem case_bd : coversQuery bdCase := by
  refine single frame_bd ⟨by decide,rfl,by decide,?_,?_⟩ ?_
  · simp only [frame_bd,List.forall_mem_cons,List.forall_mem_nil]
    decide
  · intro m ρ h sep
    exact (tests m).ax_bd m.pos h.1.1 h.1.2.1 h.1.2.2
      (sep (2,1) (by simp [frame_bd]))
  · rintro m a ⟨x,_,hx,y,_,hy,A,_,hA,hxy,he⟩
    refine ⟨env (extend (extend (extend (fun _ => m.R.word []) x) y) A),
      ⟨⟨hx,hy,hA⟩,⟨hx,⟨⟨hx,hy⟩,hA⟩⟩⟩,?_,he⟩
    simp only [Scheme.sep,frame_bd,List.forall_mem_cons,List.forall_mem_nil]
    exact ⟨hxy,by simp⟩

private def frame_ind : Scheme :=
  ⟨(.two .imp (.one .neg (.two .imp (.two .all (.lit 0) (.two .imp (.one .zero (.lit 0)) .matrix)) (.one .neg (.two .all (.lit 1) (.two .imp (.two .all (.lit 0) (.two .imp (.two .eq (.lit 0) (.lit 1)) .matrix)) (.two .all (.lit 0) (.two .imp (.two .succ (.lit 1) (.lit 0)) .matrix))))))) (.two .all (.lit 0) .matrix)),[]⟩

private theorem case_ind : coversQuery indCase := by
  refine single frame_ind ⟨by decide,rfl,by decide,?_,?_⟩ ?_
  · simp only [frame_ind,List.forall_mem_cons,List.forall_mem_nil]
    decide
  · intro m ρ h _
    exact (tests m).ax_ind m.pos h.1.1.2.2
  · rintro m a ⟨A,_,hA,he⟩
    refine ⟨env (extend (fun _ => m.R.word []) A),
      ⟨⟨⟨trivial,⟨trivial,hA⟩⟩,⟨trivial,⟨⟨trivial,⟨⟨trivial,trivial⟩,hA⟩⟩,⟨trivial,⟨⟨trivial,trivial⟩,hA⟩⟩⟩⟩⟩,⟨trivial,hA⟩⟩,?_,he⟩
    simp only [Scheme.sep,frame_ind,List.forall_mem_cons,List.forall_mem_nil]
    exact by simp

private theorem group_other : coversQuery other :=
  (combine case_eqRefl (combine case_eqSymm (combine case_eqTrans (combine case_den (combine case_ax12 (combine case_bd case_ind))))))

private def frame_congr_zero : Scheme :=
  ⟨(.two .imp (.two .eq (.name 1) (.name 0)) (.two .imp (.one .zero (.name 1)) (.one .zero (.name 0)))),[]⟩

private theorem case_congr_zero : coversQuery congr_zeroCase := by
  refine single frame_congr_zero ⟨by decide,rfl,by decide,?_,?_⟩ ?_
  · simp only [frame_congr_zero,List.forall_mem_cons,List.forall_mem_nil]
    decide
  · intro m ρ h _
    exact (tests m).ax_congr_zero m.pos h.1.1 h.1.2
  · rintro m a ⟨x,_,hx,y,_,hy,he⟩
    refine ⟨env (extend (extend (fun _ => m.R.word []) x) y),
      ⟨⟨hx,hy⟩,⟨hx,hy⟩⟩,?_,he⟩
    simp only [Scheme.sep,frame_congr_zero,List.forall_mem_cons,List.forall_mem_nil]
    exact by simp

private def frame_congr_succL : Scheme :=
  ⟨(.two .imp (.two .eq (.name 1) (.name 0)) (.two .imp (.two .succ (.name 1) (.name 2)) (.two .succ (.name 0) (.name 2)))),[]⟩

private theorem case_congr_succL : coversQuery congr_succLCase := by
  refine single frame_congr_succL ⟨by decide,rfl,by decide,?_,?_⟩ ?_
  · simp only [frame_congr_succL,List.forall_mem_cons,List.forall_mem_nil]
    decide
  · intro m ρ h _
    exact (tests m).ax_congr_succL m.pos h.2.1.2 h.1.1 h.1.2
  · rintro m a ⟨z,_,hz,x,_,hx,y,_,hy,he⟩
    refine ⟨env (extend (extend (extend (fun _ => m.R.word []) z) x) y),
      ⟨⟨hx,hy⟩,⟨⟨hx,hz⟩,⟨hy,hz⟩⟩⟩,?_,he⟩
    simp only [Scheme.sep,frame_congr_succL,List.forall_mem_cons,List.forall_mem_nil]
    exact by simp

private def frame_congr_succR : Scheme :=
  ⟨(.two .imp (.two .eq (.name 1) (.name 0)) (.two .imp (.two .succ (.name 2) (.name 1)) (.two .succ (.name 2) (.name 0)))),[]⟩

private theorem case_congr_succR : coversQuery congr_succRCase := by
  refine single frame_congr_succR ⟨by decide,rfl,by decide,?_,?_⟩ ?_
  · simp only [frame_congr_succR,List.forall_mem_cons,List.forall_mem_nil]
    decide
  · intro m ρ h _
    exact (tests m).ax_congr_succR m.pos h.2.1.1 h.1.1 h.1.2
  · rintro m a ⟨z,_,hz,x,_,hx,y,_,hy,he⟩
    refine ⟨env (extend (extend (extend (fun _ => m.R.word []) z) x) y),
      ⟨⟨hx,hy⟩,⟨⟨hz,hx⟩,⟨hz,hy⟩⟩⟩,?_,he⟩
    simp only [Scheme.sep,frame_congr_succR,List.forall_mem_cons,List.forall_mem_nil]
    exact by simp

private def frame_congr_leL : Scheme :=
  ⟨(.two .imp (.two .eq (.name 1) (.name 0)) (.two .imp (.two .le (.name 1) (.name 2)) (.two .le (.name 0) (.name 2)))),[]⟩

private theorem case_congr_leL : coversQuery congr_leLCase := by
  refine single frame_congr_leL ⟨by decide,rfl,by decide,?_,?_⟩ ?_
  · simp only [frame_congr_leL,List.forall_mem_cons,List.forall_mem_nil]
    decide
  · intro m ρ h _
    exact (tests m).ax_congr_leL m.pos h.2.1.2 h.1.1 h.1.2
  · rintro m a ⟨z,_,hz,x,_,hx,y,_,hy,he⟩
    refine ⟨env (extend (extend (extend (fun _ => m.R.word []) z) x) y),
      ⟨⟨hx,hy⟩,⟨⟨hx,hz⟩,⟨hy,hz⟩⟩⟩,?_,he⟩
    simp only [Scheme.sep,frame_congr_leL,List.forall_mem_cons,List.forall_mem_nil]
    exact by simp

private def frame_congr_leR : Scheme :=
  ⟨(.two .imp (.two .eq (.name 1) (.name 0)) (.two .imp (.two .le (.name 2) (.name 1)) (.two .le (.name 2) (.name 0)))),[]⟩

private theorem case_congr_leR : coversQuery congr_leRCase := by
  refine single frame_congr_leR ⟨by decide,rfl,by decide,?_,?_⟩ ?_
  · simp only [frame_congr_leR,List.forall_mem_cons,List.forall_mem_nil]
    decide
  · intro m ρ h _
    exact (tests m).ax_congr_leR m.pos h.2.1.1 h.1.1 h.1.2
  · rintro m a ⟨z,_,hz,x,_,hx,y,_,hy,he⟩
    refine ⟨env (extend (extend (extend (fun _ => m.R.word []) z) x) y),
      ⟨⟨hx,hy⟩,⟨⟨hz,hx⟩,⟨hz,hy⟩⟩⟩,?_,he⟩
    simp only [Scheme.sep,frame_congr_leR,List.forall_mem_cons,List.forall_mem_nil]
    exact by simp

private def frame_congr_addL : Scheme :=
  ⟨(.two .imp (.two .eq (.name 1) (.name 0)) (.two .imp (.three .add (.name 1) (.name 3) (.name 2)) (.three .add (.name 0) (.name 3) (.name 2)))),[]⟩

private theorem case_congr_addL : coversQuery congr_addLCase := by
  refine single frame_congr_addL ⟨by decide,rfl,by decide,?_,?_⟩ ?_
  · simp only [frame_congr_addL,List.forall_mem_cons,List.forall_mem_nil]
    decide
  · intro m ρ h _
    exact (tests m).ax_congr_addL m.pos h.2.1.2.1 h.2.1.2.2 h.1.1 h.1.2
  · rintro m a ⟨z,_,hz,t,_,ht,x,_,hx,y,_,hy,he⟩
    refine ⟨env (extend (extend (extend (extend (fun _ => m.R.word []) z) t) x) y),
      ⟨⟨hx,hy⟩,⟨⟨hx,hz,ht⟩,⟨hy,hz,ht⟩⟩⟩,?_,he⟩
    simp only [Scheme.sep,frame_congr_addL,List.forall_mem_cons,List.forall_mem_nil]
    exact by simp

private def frame_congr_addM : Scheme :=
  ⟨(.two .imp (.two .eq (.name 1) (.name 0)) (.two .imp (.three .add (.name 3) (.name 1) (.name 2)) (.three .add (.name 3) (.name 0) (.name 2)))),[]⟩

private theorem case_congr_addM : coversQuery congr_addMCase := by
  refine single frame_congr_addM ⟨by decide,rfl,by decide,?_,?_⟩ ?_
  · simp only [frame_congr_addM,List.forall_mem_cons,List.forall_mem_nil]
    decide
  · intro m ρ h _
    exact (tests m).ax_congr_addM m.pos h.2.1.1 h.2.1.2.2 h.1.1 h.1.2
  · rintro m a ⟨z,_,hz,t,_,ht,x,_,hx,y,_,hy,he⟩
    refine ⟨env (extend (extend (extend (extend (fun _ => m.R.word []) z) t) x) y),
      ⟨⟨hx,hy⟩,⟨⟨hz,hx,ht⟩,⟨hz,hy,ht⟩⟩⟩,?_,he⟩
    simp only [Scheme.sep,frame_congr_addM,List.forall_mem_cons,List.forall_mem_nil]
    exact by simp

private def frame_congr_addR : Scheme :=
  ⟨(.two .imp (.two .eq (.name 1) (.name 0)) (.two .imp (.three .add (.name 3) (.name 2) (.name 1)) (.three .add (.name 3) (.name 2) (.name 0)))),[]⟩

private theorem case_congr_addR : coversQuery congr_addRCase := by
  refine single frame_congr_addR ⟨by decide,rfl,by decide,?_,?_⟩ ?_
  · simp only [frame_congr_addR,List.forall_mem_cons,List.forall_mem_nil]
    decide
  · intro m ρ h _
    exact (tests m).ax_congr_addR m.pos h.2.1.1 h.2.1.2.1 h.1.1 h.1.2
  · rintro m a ⟨z,_,hz,t,_,ht,x,_,hx,y,_,hy,he⟩
    refine ⟨env (extend (extend (extend (extend (fun _ => m.R.word []) z) t) x) y),
      ⟨⟨hx,hy⟩,⟨⟨hz,ht,hx⟩,⟨hz,ht,hy⟩⟩⟩,?_,he⟩
    simp only [Scheme.sep,frame_congr_addR,List.forall_mem_cons,List.forall_mem_nil]
    exact by simp

private def frame_congr_mulL : Scheme :=
  ⟨(.two .imp (.two .eq (.name 1) (.name 0)) (.two .imp (.three .mul (.name 1) (.name 3) (.name 2)) (.three .mul (.name 0) (.name 3) (.name 2)))),[]⟩

private theorem case_congr_mulL : coversQuery congr_mulLCase := by
  refine single frame_congr_mulL ⟨by decide,rfl,by decide,?_,?_⟩ ?_
  · simp only [frame_congr_mulL,List.forall_mem_cons,List.forall_mem_nil]
    decide
  · intro m ρ h _
    exact (tests m).ax_congr_mulL m.pos h.2.1.2.1 h.2.1.2.2 h.1.1 h.1.2
  · rintro m a ⟨z,_,hz,t,_,ht,x,_,hx,y,_,hy,he⟩
    refine ⟨env (extend (extend (extend (extend (fun _ => m.R.word []) z) t) x) y),
      ⟨⟨hx,hy⟩,⟨⟨hx,hz,ht⟩,⟨hy,hz,ht⟩⟩⟩,?_,he⟩
    simp only [Scheme.sep,frame_congr_mulL,List.forall_mem_cons,List.forall_mem_nil]
    exact by simp

private def frame_congr_mulM : Scheme :=
  ⟨(.two .imp (.two .eq (.name 1) (.name 0)) (.two .imp (.three .mul (.name 3) (.name 1) (.name 2)) (.three .mul (.name 3) (.name 0) (.name 2)))),[]⟩

private theorem case_congr_mulM : coversQuery congr_mulMCase := by
  refine single frame_congr_mulM ⟨by decide,rfl,by decide,?_,?_⟩ ?_
  · simp only [frame_congr_mulM,List.forall_mem_cons,List.forall_mem_nil]
    decide
  · intro m ρ h _
    exact (tests m).ax_congr_mulM m.pos h.2.1.1 h.2.1.2.2 h.1.1 h.1.2
  · rintro m a ⟨z,_,hz,t,_,ht,x,_,hx,y,_,hy,he⟩
    refine ⟨env (extend (extend (extend (extend (fun _ => m.R.word []) z) t) x) y),
      ⟨⟨hx,hy⟩,⟨⟨hz,hx,ht⟩,⟨hz,hy,ht⟩⟩⟩,?_,he⟩
    simp only [Scheme.sep,frame_congr_mulM,List.forall_mem_cons,List.forall_mem_nil]
    exact by simp

private def frame_congr_mulR : Scheme :=
  ⟨(.two .imp (.two .eq (.name 1) (.name 0)) (.two .imp (.three .mul (.name 3) (.name 2) (.name 1)) (.three .mul (.name 3) (.name 2) (.name 0)))),[]⟩

private theorem case_congr_mulR : coversQuery congr_mulRCase := by
  refine single frame_congr_mulR ⟨by decide,rfl,by decide,?_,?_⟩ ?_
  · simp only [frame_congr_mulR,List.forall_mem_cons,List.forall_mem_nil]
    decide
  · intro m ρ h _
    exact (tests m).ax_congr_mulR m.pos h.2.1.1 h.2.1.2.1 h.1.1 h.1.2
  · rintro m a ⟨z,_,hz,t,_,ht,x,_,hx,y,_,hy,he⟩
    refine ⟨env (extend (extend (extend (extend (fun _ => m.R.word []) z) t) x) y),
      ⟨⟨hx,hy⟩,⟨⟨hz,ht,hx⟩,⟨hz,ht,hy⟩⟩⟩,?_,he⟩
    simp only [Scheme.sep,frame_congr_mulR,List.forall_mem_cons,List.forall_mem_nil]
    exact by simp

private theorem group_congruence : coversQuery congruence :=
  (combine case_congr_zero (combine case_congr_succL (combine case_congr_succR (combine case_congr_leL (combine case_congr_leR (combine case_congr_addL (combine case_congr_addM (combine case_congr_addR (combine case_congr_mulL (combine case_congr_mulM case_congr_mulR))))))))))

private def frame_vac_eq : Scheme :=
  ⟨(.two .imp (.two .eq (.name 2) (.name 1)) (.two .all (.name 0) (.two .eq (.name 2) (.name 1)))),[(0,2),(0,1)]⟩

private theorem case_vac_eq : coversQuery vac_eqCase := by
  refine single frame_vac_eq ⟨by decide,rfl,by decide,?_,?_⟩ ?_
  · simp only [frame_vac_eq,List.forall_mem_cons,List.forall_mem_nil]
    decide
  · intro m ρ h sep
    exact (tests m).ax_vac_eq m.pos h.1.1 h.1.2 h.2.1
      (sep (0,2) (by simp [frame_vac_eq]))
      (sep (0,1) (by simp [frame_vac_eq]))
  · rintro m a ⟨y,_,hy,z,_,hz,x,_,hx,⟨hxy,hxz⟩,he⟩
    refine ⟨env (extend (extend (extend (fun _ => m.R.word []) y) z) x),
      ⟨⟨hy,hz⟩,⟨hx,⟨hy,hz⟩⟩⟩,?_,he⟩
    simp only [Scheme.sep,frame_vac_eq,List.forall_mem_cons,List.forall_mem_nil]
    exact ⟨hxy,hxz,by simp⟩

private def frame_vac_zero : Scheme :=
  ⟨(.two .imp (.one .zero (.name 1)) (.two .all (.name 0) (.one .zero (.name 1)))),[(0,1)]⟩

private theorem case_vac_zero : coversQuery vac_zeroCase := by
  refine single frame_vac_zero ⟨by decide,rfl,by decide,?_,?_⟩ ?_
  · simp only [frame_vac_zero,List.forall_mem_cons,List.forall_mem_nil]
    decide
  · intro m ρ h sep
    exact (tests m).ax_vac_zero m.pos h.1 h.2.1
      (sep (0,1) (by simp [frame_vac_zero]))
  · rintro m a ⟨y,_,hy,x,_,hx,hxy,he⟩
    refine ⟨env (extend (extend (fun _ => m.R.word []) y) x),
      ⟨hy,⟨hx,hy⟩⟩,?_,he⟩
    simp only [Scheme.sep,frame_vac_zero,List.forall_mem_cons,List.forall_mem_nil]
    exact ⟨hxy,by simp⟩

private def frame_vac_succ : Scheme :=
  ⟨(.two .imp (.two .succ (.name 2) (.name 1)) (.two .all (.name 0) (.two .succ (.name 2) (.name 1)))),[(0,2),(0,1)]⟩

private theorem case_vac_succ : coversQuery vac_succCase := by
  refine single frame_vac_succ ⟨by decide,rfl,by decide,?_,?_⟩ ?_
  · simp only [frame_vac_succ,List.forall_mem_cons,List.forall_mem_nil]
    decide
  · intro m ρ h sep
    exact (tests m).ax_vac_succ m.pos h.1.1 h.1.2 h.2.1
      (sep (0,2) (by simp [frame_vac_succ]))
      (sep (0,1) (by simp [frame_vac_succ]))
  · rintro m a ⟨y,_,hy,z,_,hz,x,_,hx,⟨hxy,hxz⟩,he⟩
    refine ⟨env (extend (extend (extend (fun _ => m.R.word []) y) z) x),
      ⟨⟨hy,hz⟩,⟨hx,⟨hy,hz⟩⟩⟩,?_,he⟩
    simp only [Scheme.sep,frame_vac_succ,List.forall_mem_cons,List.forall_mem_nil]
    exact ⟨hxy,hxz,by simp⟩

private def frame_vac_add : Scheme :=
  ⟨(.two .imp (.three .add (.name 3) (.name 2) (.name 1)) (.two .all (.name 0) (.three .add (.name 3) (.name 2) (.name 1)))),[(0,3),(0,2),(0,1)]⟩

private theorem case_vac_add : coversQuery vac_addCase := by
  refine single frame_vac_add ⟨by decide,rfl,by decide,?_,?_⟩ ?_
  · simp only [frame_vac_add,List.forall_mem_cons,List.forall_mem_nil]
    decide
  · intro m ρ h sep
    exact (tests m).ax_vac_add m.pos h.1.1 h.1.2.1 h.1.2.2 h.2.1
      (sep (0,3) (by simp [frame_vac_add]))
      (sep (0,2) (by simp [frame_vac_add]))
      (sep (0,1) (by simp [frame_vac_add]))
  · rintro m a ⟨y,_,hy,z,_,hz,t,_,ht,x,_,hx,⟨hxy,hxz,hxt⟩,he⟩
    refine ⟨env (extend (extend (extend (extend (fun _ => m.R.word []) y) z) t) x),
      ⟨⟨hy,hz,ht⟩,⟨hx,⟨hy,hz,ht⟩⟩⟩,?_,he⟩
    simp only [Scheme.sep,frame_vac_add,List.forall_mem_cons,List.forall_mem_nil]
    exact ⟨hxy,hxz,hxt,by simp⟩

private def frame_vac_mul : Scheme :=
  ⟨(.two .imp (.three .mul (.name 3) (.name 2) (.name 1)) (.two .all (.name 0) (.three .mul (.name 3) (.name 2) (.name 1)))),[(0,3),(0,2),(0,1)]⟩

private theorem case_vac_mul : coversQuery vac_mulCase := by
  refine single frame_vac_mul ⟨by decide,rfl,by decide,?_,?_⟩ ?_
  · simp only [frame_vac_mul,List.forall_mem_cons,List.forall_mem_nil]
    decide
  · intro m ρ h sep
    exact (tests m).ax_vac_mul m.pos h.1.1 h.1.2.1 h.1.2.2 h.2.1
      (sep (0,3) (by simp [frame_vac_mul]))
      (sep (0,2) (by simp [frame_vac_mul]))
      (sep (0,1) (by simp [frame_vac_mul]))
  · rintro m a ⟨y,_,hy,z,_,hz,t,_,ht,x,_,hx,⟨hxy,hxz,hxt⟩,he⟩
    refine ⟨env (extend (extend (extend (extend (fun _ => m.R.word []) y) z) t) x),
      ⟨⟨hy,hz,ht⟩,⟨hx,⟨hy,hz,ht⟩⟩⟩,?_,he⟩
    simp only [Scheme.sep,frame_vac_mul,List.forall_mem_cons,List.forall_mem_nil]
    exact ⟨hxy,hxz,hxt,by simp⟩

private def frame_vac_le : Scheme :=
  ⟨(.two .imp (.two .le (.name 2) (.name 1)) (.two .all (.name 0) (.two .le (.name 2) (.name 1)))),[(0,2),(0,1)]⟩

private theorem case_vac_le : coversQuery vac_leCase := by
  refine single frame_vac_le ⟨by decide,rfl,by decide,?_,?_⟩ ?_
  · simp only [frame_vac_le,List.forall_mem_cons,List.forall_mem_nil]
    decide
  · intro m ρ h sep
    exact (tests m).ax_vac_le m.pos h.1.1 h.1.2 h.2.1
      (sep (0,2) (by simp [frame_vac_le]))
      (sep (0,1) (by simp [frame_vac_le]))
  · rintro m a ⟨y,_,hy,z,_,hz,x,_,hx,⟨hxy,hxz⟩,he⟩
    refine ⟨env (extend (extend (extend (fun _ => m.R.word []) y) z) x),
      ⟨⟨hy,hz⟩,⟨hx,⟨hy,hz⟩⟩⟩,?_,he⟩
    simp only [Scheme.sep,frame_vac_le,List.forall_mem_cons,List.forall_mem_nil]
    exact ⟨hxy,hxz,by simp⟩

private theorem group_vacuity : coversQuery vacuity :=
  (combine case_vac_eq (combine case_vac_zero (combine case_vac_succ (combine case_vac_add (combine case_vac_mul case_vac_le)))))

theorem schemes :
    ∃ schemes : List Scheme, (∀ s ∈ schemes, s.good) ∧
      (∀ {m : Model} {a : m.R.Word}, (tests m).ax m.pos a →
        (∃ B ∈ m.T.axioms, a = m.R.word (word B)) ∨
          ∃ s ∈ schemes, ∃ ρ : Env m, s.root.checks ρ ∧ s.sep ρ ∧ s.root.eval ρ = a) :=
  (combine group_propositional (combine group_quantifier (combine group_other (combine group_congruence (combine group_vacuity basic)))))

end
end SIT.FragAxiom

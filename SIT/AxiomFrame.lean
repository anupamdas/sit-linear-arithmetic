import SIT.NodeEntries
import SIT.NodeEquation
import SIT.NodeType
import SIT.OrdinaryLaws

/-!
# A finite axiom context and its logical replay template

A letter stands for every displayed term in the context, with repeated
terms denoting the same letter. Equations at the displayed constructors
are used only in the elimination direction. Only leaves need singleton
certificates. In particular the induction matrix uses the two positive
type certificates already generated at its entry.
-/

namespace SIT.AxiomFrame
open Form Semantics Scan Words NodeCert
open Scan.Grammar (counts)
open Param (Model)
open OrdinaryH (tests checker labels reads)
open NodeEquation
open UniformB (provAt Proves)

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

def eval (ρ : Env m) : Term → m.R.Word
  | lit i => m.R.word (varWord i)
  | one d a => m.R.word [d] ⋄ eval ρ a
  | two d a b => m.R.word [d] ⋄ eval ρ a ⋄ eval ρ b
  | three d a b c => m.R.word [d] ⋄ (eval ρ a ⋄ eval ρ b) ⋄ eval ρ c
  | t => ρ t

def checks (ρ : Env m) : Term → Prop
  | name i => (ρ (.name i)).isName
  | arg i => counts.form m (ρ (.arg i))
  | matrix => (tests m).matrix (ρ .matrix)
  | lit _ => True
  | one _ a => checks ρ a
  | two _ a b => checks ρ a ∧ checks ρ b
  | three _ a b c => checks ρ a ∧ checks ρ b ∧ checks ρ c

noncomputable def literal (i : Nat) : F :=
  all 0 (imp (hole (.lit i) 0) (Numeral.num 0 (pack (varWord i))).embed)

noncomputable def ps : Term → List F
  | name i => [cert (varTest .plain) (hole (.name i))]
  | arg i => [cert (test .plain) (hole (.arg i))]
  | matrix => [cert (test .bounded) (hole .matrix),cert (test .absent) (hole .matrix)]
  | lit i => [literal i]
  | one d a => eq1 d (.one d a) a :: a.ps
  | two d a b => eq2 d (.two d a b) a b :: (a.ps ++ b.ps)
  | three d a b c => eq3 d (.three d a b c) a b c :: (a.ps ++ b.ps ++ c.ps)

theorem ps_wf (t : Term) : ∀ p ∈ t.ps, p.WF := by
  induction t with
  | name i => simp only [ps,List.mem_singleton,forall_eq]; exact var_cert_wf (variableClass .plain) _
  | arg i => simp only [ps,List.mem_singleton,forall_eq]; exact var_cert_wf (formulaClass .plain) _
  | matrix =>
    simp only [ps,List.forall_mem_cons,List.forall_mem_nil,and_true]
    exact ⟨var_cert_wf (formulaClass .bounded) _,var_cert_wf (formulaClass .absent) _,by simp⟩
  | lit i =>
    simp only [ps,List.mem_singleton,forall_eq]
    exact ⟨trivial,(Aux.wf_embed _).mpr (Numeral.wf ..)⟩
  | one d a ih =>
    simp only [ps,List.forall_mem_cons]
    exact ⟨⟨trivial,(Aux.wf_embed _).mpr (Aux.ctor1_wf _),trivial⟩,ih⟩
  | two d a b ha hb =>
    simp only [ps,List.forall_mem_cons,List.forall_mem_append]
    exact ⟨⟨trivial,(Aux.wf_embed _).mpr (Aux.ctor_wf _),trivial,trivial⟩,ha,hb⟩
  | three d a b c ha hb hc =>
    simp only [ps,List.forall_mem_cons,List.forall_mem_append]
    exact ⟨⟨trivial,(Aux.wf_embed _).mpr (Aux.ctor3_wf _),trivial,trivial,trivial⟩,⟨ha,hb⟩,hc⟩

noncomputable def val (m : Model) (U : Term → m.D → Prop) : Env m :=
  fun t => by
    classical
    exact if h : ∃ w, Represents m (U t) w then h.choose else (m.R.stream m.ind).empty

theorem chosen {c : Class} {U : Term → m.D → Prop} {t : Term} (h : Has c m (U t)) :
    c.check m (val m U t) ∧ Represents m (U t) (val m U t) := by
  obtain ⟨w,hw,hr⟩ := h
  have hs : ∃ w, Represents m (U t) w := ⟨w,hr⟩
  have he : hs.choose = w := (hr.word _).mp ((hs.choose_spec _).mpr rfl)
  rw [val,dif_pos hs,he]
  exact ⟨hw,hr⟩

open Scan.Grammar (slots formTags)
open NameDescriptions (headers)
open NodeLayout (Data)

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

def hit {W : List Nat} {k : Nat} {A : Fm} {p t : m.R.Word}
    (h : Data W k A p t) (ρ f : Env m) (a : Term) : Prop :=
  if a.flag then (m.R.stream m.ind).lookup t (a.eval ρ) (m.R.word (headers W) ⋄ f a)
  else NameDescriptions.Describes W h.cap (a.eval ρ) (m.R.word (headers W) ⋄ f a)

end Term

structure Scheme where
  root : Term
  ne : List (Nat × Nat)

def Scheme.sep {m : Model} (s : Scheme) (ρ : Env m) :=
  ∀ p ∈ s.ne, ρ (.name p.1) ≠ ρ (.name p.2)

def Scheme.good (s : Scheme) :=
  s.root.valid ∧ s.root.flag ∧ s.root.level ≤ 9 ∧
    (∀ p ∈ s.ne, Term.name p.1 ∈ s.root.subs ∧ Term.name p.2 ∈ s.root.subs) ∧
    ∀ {m : Model} (ρ : Env m), s.root.checks ρ → s.sep ρ → (tests m).ax (s.root.eval ρ)

end SIT.AxiomFrame

import SIT.FragCheckBinaryLibrary
import SIT.FragCalcNameType
import SIT.FragNodePass

/-! # All atomic constructors and all node certificate tests -/
namespace SIT.FragNode.Atomic
open FragTable FragScan FragScan.Grammar FragCheck FragMatrixScan FragLengthGraph
open Form Words Semantics Pass
noncomputable section
abbrev J := Fin 3
abbrev F := Form J
def tags : List Tok := [.zero,.eq,.succ,.le,.add,.mul]
def payload {m : Model} (d : Tok) (w : J → m.R.Word) :=
  match (slots d).length with
  | 1 => w 0
  | 2 => w 0 ⋄ w 1
  | _ => w 0 ⋄ w 1 ⋄ w 2

def wordOf {m : Model} (d : Tok) (w : J → m.R.Word) :=
  m.R.word [d] ⋄ payload d w

def flag : Request → Bool
  | .absent | .matrix => true
  | _ => false

def claim (i : Nat) : Request → Test
  | .form => tallies.form
  | .well => fun _ => WellBounds
  | .absent => fun _ => Absent
  | .sign k b => fun m => Guarded.holds m lengthF k b
  | .matrix => fun m => Guarded.matrix m lengthF i

def judge (i : Nat) : (r : Request) → Graph [0] (coded (claim i r))
  | .form => isForm
  | .well => isWellBound
  | .absent => isAbsent
  | .sign k b => isRank lengthF k b
  | .matrix => isMatrix lengthF i

theorem judge_eq (i : Nat) (r : Request) : (judge i r).body = test i r := by cases r <;> rfl

variable {d : Tok} {m : Model} {w : J → m.R.Word} {i : Nat}

theorem atom_form (h : d ∈ tags) (u : ∀ j, (w j).isName) :
    tallies.form m (wordOf d w) := by
  simp [tags] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl
  · exact tallies.form_zero (u 0)
  · exact tallies.form_eq (u 0) (u 1)
  · exact tallies.form_succ (u 0) (u 1)
  · exact tallies.form_le (u 0) (u 1)
  · exact tallies.form_add (u 0) (u 1) (u 2)
  · exact tallies.form_mul (u 0) (u 1) (u 2)

theorem rank (h : d ∈ tags) (u : ∀ j, (w j).isName) (k : Nat) (b : Bool) :
    Guarded.holds m lengthF k b (wordOf d w) := by
  have hf := atom_form h u
  unfold wordOf at hf ⊢
  rw [Guarded.head (by intro e; subst d; simp [tags] at h) hf]
  simp [tags] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> simp [Fold.body,Fold.token_eq]

theorem side (h : d ∈ tags) (u : ∀ j, (w j).isName) :
    WellBounds (wordOf d w) ∧
      ((∀ j, w j ≠ m.R.word (varWord 1)) → Absent (wordOf d w)) := by
  have l := Laws.name (u 0)
  have r := Laws.name (u 1)
  have s := Laws.name (u 2)
  have branch : ∃ P Q, Laws (payload d w) P Q ∧ P ∧
      ((∀ j, w j ≠ m.R.word (varWord 1)) → Q) := by
    unfold payload
    split
    · exact ⟨_,_,l,trivial,fun a => a 0⟩
    · exact ⟨_,_,l.cat r,⟨trivial,trivial⟩,fun a => ⟨a 0,a 1⟩⟩
    · exact ⟨_,_,l.cat (r.cat s),⟨trivial,trivial,trivial⟩,fun a => ⟨a 0,a 1,a 2⟩⟩
  obtain ⟨_,_,t,f,g⟩ := branch
  have z := t.tag (d := d) (by intro e; subst d; simp [tags] at h)
    (by intro e; subst d; simp [tags] at h) (by intro e; subst d; simp [tags] at h)
  exact ⟨(z.bound_iff.mpr f).2,fun a => z.absent_iff.mpr (g a)⟩

theorem valid (h : d ∈ tags) (r : Request) (u : ∀ j, Names.named (flag r) m (w j)) :
    claim i r m (wordOf d w) := by
  have v := fun j => (u j).1
  cases r with
  | form => exact atom_form h v
  | well => exact (side h v).1
  | absent => exact (side h v).2 (fun j => (u j).2 rfl)
  | sign k b => exact rank h v k b
  | matrix => exact ⟨atom_form h v,(side h v).1,(side h v).2 (fun j => (u j).2 rfl),rank h v _ _⟩

def raw (d : Tok) : F :=
  match (slots d).length with
  | 1 => ex 2 (conj (ctor1 d).body.embed (hole 0 2))
  | 2 => ex 2 (ex 3 (conj (ctor d).body.embed (conj (hole 0 2) (hole 1 3))))
  | _ => ex 2 (ex 3 (ex 4 (conj (ctor3 d).body.embed
      (conj (hole 0 2) (conj (hole 1 3) (hole 2 4))))))

theorem raw_wf (d : Tok) : (raw d).WF := by
  unfold raw
  split
  · exact ⟨(Aux.wf_embed _).mpr (ctor1 d).wf,trivial⟩
  · exact ⟨(Aux.wf_embed _).mpr (ctor d).wf,trivial,trivial⟩
  · exact ⟨(Aux.wf_embed _).mpr (ctor3 d).wf,trivial,trivial,trivial⟩

private theorem fresh_embed {a : Fm} {j : Nat} (h : a.Fresh j) : (a.embed : F).Fresh j := by
  unfold embed
  induction a with
  | hole i => cases i
  | all _ _ ih => exact Or.imp_right ih h
  | bd _ _ _ ih => exact ⟨h.1,Or.imp_right ih h.2⟩
  | _ => simp_all [subst,Fresh]

theorem fresh (d : Tok) {j : Nat} (hj : j ≠ 0) : (raw d).Fresh j := by
  by_cases a : j = 2
  · unfold raw; split <;> exact Or.inl a
  unfold raw
  split
  · exact Or.inr ⟨fresh_embed ((ctor1 d).fresh _ (by simp [hj,a])),a⟩
  · by_cases b : j = 3
    · exact Or.inr (Or.inl b)
    exact Or.inr (Or.inr ⟨fresh_embed ((ctor d).fresh _ (by simp [hj,a,b])),a,b⟩)
  · by_cases b : j = 3
    · exact Or.inr (Or.inl b)
    by_cases c : j = 4
    · exact Or.inr (Or.inr (Or.inl c))
    exact Or.inr (Or.inr (Or.inr ⟨fresh_embed ((ctor3 d).fresh _ (by simp [hj,a,b,c])),a,b,c⟩))

theorem sat_raw (d : Tok) {U : J → m.D → Prop} (u : ∀ j a, U j a ↔ a = (w j).code) (σ : Val m.D) :
    Aux.sat m.M U σ (raw d) ↔ σ 0 = (wordOf d w).code := by
  unfold raw wordOf payload
  split <;> simp only [Aux.sat_ex,Aux.sat_conj,Aux.sat,Aux.sat_embed,(ctor1 d).sat m,
    (ctor d).sat m,(ctor3 d).sat m,G1,G2,G3,u,set_self,set_other (by decide : 0 ≠ 2),
    set_other (by decide : 0 ≠ 3),set_other (by decide : 0 ≠ 4),
    set_other (by decide : 2 ≠ 3),set_other (by decide : 2 ≠ 4),set_other (by decide : 3 ≠ 4)]
  · constructor
    · rintro ⟨_,⟨a,h,e⟩,rfl⟩
      exact e.symm.trans (by rw [FragWord.Word.code_inj m.ind h])
    · exact fun e => ⟨_,⟨_,rfl,e.symm⟩,rfl⟩
  · constructor
    · rintro ⟨_,_,⟨a,b,h,k,e⟩,rfl,rfl⟩
      rw [FragWord.Word.code_inj m.ind h,FragWord.Word.code_inj m.ind k] at e
      exact e.symm
    · exact fun e => ⟨_,_,⟨_,_,rfl,rfl,e.symm⟩,rfl,rfl⟩
  · constructor
    · rintro ⟨_,_,_,⟨a,b,c,h,k,l,e⟩,rfl,rfl,rfl⟩
      rw [FragWord.Word.code_inj m.ind h,FragWord.Word.code_inj m.ind k,FragWord.Word.code_inj m.ind l] at e
      exact e.symm
    · exact fun e => ⟨_,_,_,⟨_,_,_,rfl,rfl,rfl,e.symm⟩,rfl,rfl,rfl⟩

open FragPositive
open NodeCert (cert_wf)
open Patterns (chain)
def arg (A : F) := (fol J).atVar 0 A
def prems (r : Request) (p : J → Nat → F) :=
  [NodeCert.cert (Names.varType (flag r)) (p 0),
   NodeCert.cert (Names.varType (flag r)) (p 1),
   NodeCert.cert (Names.varType (flag r)) (p 2)]
def goal (d : Tok) (i : Nat) (r : Request) := NodeCert.cert (judge i r).body (arg (raw d))

theorem proof (hi : 1 ≤ i) (hd : d ∈ tags) (r : Request) :
    FragCalc.Provable (T i).allowed (T i).axioms (chain (prems r hole) (goal d i r)) := by
  have wf (j) := NodeCert.cert_wf (Names.varType_wf (flag r))
    (p := hole (P := J) j) (fun _ => trivial)
  have body (j) : (arg (raw d) j).WF := by
    unfold arg Logic.atVar
    split
    · exact raw_wf d
    · exact ⟨trivial,raw_wf d⟩
  refine complete_aux ⟨wf 0,wf 1,wf 2,cert_wf (judge i r).wf body⟩ ?_
  intro D R H U σ x y z
  let m := words H hi
  have cert (j : J) : State m (Names.named (flag r)) (U j) := by
    apply (sat_cert (m := m) U σ (Names.judge (flag r)) (A := hole j)
      (p := U j) (fun _ _ => Iff.rfl)).mp
    have hj : j = 0 ∨ j = 1 ∨ j = 2 := (by decide : ∀ j : J, j = 0 ∨ j = 1 ∨ j = 2) j
    rcases hj with rfl|rfl|rfl <;> assumption
  have ex (j : J) : ∃ v : m.R.Word, Names.named (flag r) m v ∧ ∀ a, U j a ↔ a = v.code := by
    obtain ⟨a,ha⟩ := (cert j).1
    obtain ⟨⟨v,e,p⟩,un⟩ := (cert j).2 a ha
    exact ⟨v,p,fun b => ⟨fun h => (un _ h).symm.trans e.symm,fun h => (h.trans e).symm ▸ ha⟩⟩
  let w (j : J) := Classical.choose (ex j)
  have t (j) : Names.named (flag r) m (w j) ∧ ∀ a, U j a ↔ a = (w j).code :=
    Classical.choose_spec (ex j)
  have argSem (τ : Val m.D) (j) :
      Aux.sat m.M U τ (arg (raw d) j) ↔ τ j = (wordOf d w).code := by
    have e := sat_raw (w := w) (U := U) d (fun j => (t j).2)
    unfold arg Logic.atVar
    split
    · next h => rw [h]; exact e τ
    · next h => simp [fol,Aux.sat,Str.atomic,Form.eq,h,e]
  exact (sat_cert (m := m) U σ (judge i r) (p := fun a => a = (wordOf d w).code) argSem).mpr
    ⟨⟨_,rfl⟩,fun _ h => ⟨⟨_,h.symm,valid hd r (fun j => (t j).1)⟩,fun _ g => h.trans g.symm⟩⟩

def prev (W : List Nat) (j : J) := (fol J).prefix W (hole j 0)
def wrapped (W : List Nat) (d : Tok) := (fol J).prefix W ((raw d).subst (pass W 0))
def assumptions (W : List Nat) (r : Request) := prems r (fun j => arg (prev W j))
def output (W : List Nat) (d : Tok) (i : Nat) (r : Request) :=
  NodeCert.cert (test i r) (arg (wrapped W d))

private theorem cert_sub (f : Fm) (A : Nat → F) (g : J → Nat → F) :
    (NodeCert.cert f A).subst g = NodeCert.cert f (fun j => (A j).subst g) := by
  simp only [NodeCert.cert,ex,conj,Form.eq,subst,subst_embed]

theorem stable (hi : 1 ≤ i) (hd : d ∈ tags) (r : Request) :
    ∃ xs : List Nat, ∀ W, 0 ∉ W → (∀ j ∈ xs, j ≠ 0 → j ∈ W) →
      FragCalc.Stable (T i).allowed (T i).axioms
        (chain (assumptions W r) (output W d i r)) := by
  obtain ⟨xs,h⟩ := FragCalc.stable_template (proof hi hd r) 0
  refine ⟨xs,?_⟩
  intro W hw cover
  have e := FragCalc.Stable.rewrap_context (ι := (T i).allowed) (b := (T i).axioms)
    (W := W) 0 (NodeCert.cert (judge i r).body (hole (0 : J)))
    (cert_wf (judge i r).wf (fun _ => trivial)) (fun _ => raw d)
    (fun _ => raw_wf _) (fun _ j hj => fresh _ (fun p => hw (p ▸ hj)))
  rw [cert_sub,cert_sub] at e
  have out : FragCalc.Stable (T i).allowed (T i).axioms
      (imp ((goal d i r).subst (pass W 0)) (output W d i r)) := by
    rw [goal,cert_sub,output,← judge_eq]
    exact (FragCalc.Stable.modal _ _ J).eqv_fwd e
  have g := h W cover
  simp only [prems,chain,List.foldr,subst,cert_sub] at g
  let core := FragCalc.Stable.core (T i).allowed (T i).axioms J
  exact (core.post (core.post (core.post out _) _) _).mp g

end
end SIT.FragNode.Atomic

import SIT.NodeRules

/-! Proving each output certificate in the original calculus with auxiliary
letters. The letters never occur in an induction axiom. -/
namespace SIT.NodeCert
open Form Semantics Scan Words Aux
open Param (Model)
open Patterns (chain)
open Arithmetic (base)
open Scan.Grammar (formTags slots)
abbrev F := Form Nat
variable {m : Model} {d : Tok} {s : Mode} {A B C T : Class}

noncomputable def raw1 (d : Tok) : F :=
  ex 2 (conj (ctor1 d).embed (hole 0 2))
noncomputable def raw2 (d : Tok) : F :=
  ex 2 (ex 3 (conj (ctor d).embed (conj (hole 0 2) (hole 1 3))))
noncomputable def raw3 (d : Tok) : F :=
  ex 2 (ex 3 (ex 4 (conj (ctor3 d).embed (conj (hole 0 2) (conj (hole 1 3) (hole 2 4))))))

def goal (T : Class) (a : F) := cert T.formula ((fol Nat).atVar 0 a)
def fact (T : Class) (i : Nat) := cert T.formula (hole i : Nat → F)
def apart : F := all 0 (imp (hole 0 0) (neg (hole 1 0)))

theorem raw1_wf (d : Tok) : (raw1 d).WF := ⟨(wf_embed _).mpr (ctor1_wf _),trivial⟩
theorem raw2_wf (d : Tok) : (raw2 d).WF := ⟨(wf_embed _).mpr (ctor_wf _),trivial,trivial⟩
theorem raw3_wf (d : Tok) : (raw3 d).WF :=
  ⟨(wf_embed _).mpr (ctor3_wf _),trivial,trivial,trivial⟩

theorem sat1 (m : Model) (U : Nat → m.D → Prop) (σ : Val m.D) (d : Tok) :
    sat m.M U σ (raw1 d) ↔ ∃ a : m.R.Word, (m.R.word [d] ⋄ a).code = σ 0 ∧ U 0 a.code := by
  simp only [raw1,sat_ex,sat_conj,sat_embed,sat_ctor1,set_self,set_other (by decide : 0 ≠ 2)]
  constructor
  · rintro ⟨_,⟨a,rfl,e⟩,ha⟩; exact ⟨a,e,ha⟩
  · rintro ⟨a,e,ha⟩; exact ⟨_,⟨a,rfl,e⟩,ha⟩

theorem sat2 (m : Model) (U : Nat → m.D → Prop) (σ : Val m.D) (d : Tok) :
    sat m.M U σ (raw2 d) ↔ ∃ a b : m.R.Word, (m.R.word [d] ⋄ a ⋄ b).code = σ 0 ∧
      U 0 a.code ∧ U 1 b.code := by
  simp only [raw2,sat_ex,sat_conj,sat_embed,sat_ctor,set_self,
    set_other (by decide : 0 ≠ 2),
    set_other (by decide : 0 ≠ 3),
    set_other (by decide : 2 ≠ 3)]
  constructor
  · rintro ⟨_,_,⟨a,b,rfl,rfl,e⟩,ha,hb⟩; exact ⟨a,b,e,ha,hb⟩
  · rintro ⟨a,b,e,ha,hb⟩; exact ⟨_,_,⟨a,b,rfl,rfl,e⟩,ha,hb⟩

theorem sat3 (m : Model) (U : Nat → m.D → Prop) (σ : Val m.D) (d : Tok) :
    sat m.M U σ (raw3 d) ↔ ∃ a b c : m.R.Word, (m.R.word [d] ⋄ a ⋄ b ⋄ c).code = σ 0 ∧
      U 0 a.code ∧ U 1 b.code ∧ U 2 c.code := by
  simp only [raw3,sat_ex,sat_conj,sat_embed,sat_ctor3,set_self,
    set_other (by decide : 0 ≠ 2),
    set_other (by decide : 0 ≠ 3),
    set_other (by decide : 2 ≠ 3),
    set_other (by decide : 0 ≠ 4),
    set_other (by decide : 2 ≠ 4),
    set_other (by decide : 3 ≠ 4)]
  constructor
  · rintro ⟨_,_,_,⟨a,b,c,rfl,rfl,rfl,e⟩,ha,hb,hc⟩; exact ⟨a,b,c,e,ha,hb,hc⟩
  · rintro ⟨a,b,c,e,ha,hb,hc⟩; exact ⟨_,_,_,⟨a,b,c,rfl,rfl,rfl,e⟩,ha,hb,hc⟩

theorem intro1 (h : ∀ (m : Model) (a : m.R.Word), A.check m a →
    T.check m (m.R.word [d] ⋄ a)) :
    Provable base (chain [fact A 0] (goal T (raw1 d))) := by
  refine complete ⟨var_cert_wf A _,raw_cert_wf T (raw1_wf _)⟩ ?_
  intro D nd M hm hi U σ
  let m : Model := ⟨D,M,ringOps hm,hi⟩
  change sat m.M U σ (fact A 0) → sat m.M U σ (goal T (raw1 d))
  intro h0
  obtain ⟨a,ha,ra⟩ := (sat_cert_var A m U σ 0).mp h0
  apply (sat_cert_node T m U σ (Q := fun y => ∃ a : m.R.Word, (m.R.word [d] ⋄ a).code = y ∧ U 0 a.code)
    (fun τ => sat1 m U τ d)).mpr
  refine ⟨_,h m a ha,fun y => ?_⟩
  simp [ra.word,eq_comm (a := y)]

theorem intro2 (h : ∀ (m : Model) (a b : m.R.Word), A.check m a → B.check m b →
    T.check m (m.R.word [d] ⋄ a ⋄ b)) :
    Provable base (chain [fact A 0,fact B 1] (goal T (raw2 d))) := by
  refine complete ⟨var_cert_wf A _,var_cert_wf B _,raw_cert_wf T (raw2_wf _)⟩ ?_
  intro D nd M hm hi U σ
  let m : Model := ⟨D,M,ringOps hm,hi⟩
  change sat m.M U σ (fact A 0) →
    sat m.M U σ (fact B 1) → sat m.M U σ (goal T (raw2 d))
  intro h0 h1
  obtain ⟨a,ha,ra⟩ := (sat_cert_var A m U σ 0).mp h0
  obtain ⟨b,hb,rb⟩ := (sat_cert_var B m U σ 1).mp h1
  apply (sat_cert_node T m U σ (Q := fun y => ∃ a b : m.R.Word, (m.R.word [d] ⋄ a ⋄ b).code = y ∧ U 0 a.code ∧ U 1 b.code)
    (fun τ => sat2 m U τ d)).mpr
  refine ⟨_,h m a b ha hb,fun y => ?_⟩
  simp [ra.word,rb.word,eq_comm (a := y)]

theorem intro3 (h : ∀ (m : Model) (a b c : m.R.Word), A.check m a → B.check m b → C.check m c →
    T.check m (m.R.word [d] ⋄ a ⋄ b ⋄ c)) :
    Provable base (chain [fact A 0,fact B 1,fact C 2] (goal T (raw3 d))) := by
  refine complete ⟨var_cert_wf A _,var_cert_wf B _,var_cert_wf C _,raw_cert_wf T (raw3_wf _)⟩ ?_
  intro D nd M hm hi U σ
  let m : Model := ⟨D,M,ringOps hm,hi⟩
  change sat m.M U σ (fact A 0) →
    sat m.M U σ (fact B 1) →
    sat m.M U σ (fact C 2) → sat m.M U σ (goal T (raw3 d))
  intro h0 h1 h2
  obtain ⟨a,ha,ra⟩ := (sat_cert_var A m U σ 0).mp h0
  obtain ⟨b,hb,rb⟩ := (sat_cert_var B m U σ 1).mp h1
  obtain ⟨c,hc,rc⟩ := (sat_cert_var C m U σ 2).mp h2
  apply (sat_cert_node T m U σ (Q := fun y => ∃ a b c : m.R.Word, (m.R.word [d] ⋄ a ⋄ b ⋄ c).code = y ∧ U 0 a.code ∧ U 1 b.code ∧ U 2 c.code)
    (fun τ => sat3 m U τ d)).mpr
  refine ⟨_,h m a b c ha hb hc,fun y => ?_⟩
  simp [ra.word,rb.word,rc.word,eq_comm (a := y)]
  constructor
  · rintro ⟨_,_,_,e,rfl,rfl,rfl⟩; exact e
  · intro h; exact ⟨_,_,_,h,rfl,rfl,rfl⟩

theorem introApart (h : ∀ (m : Model) (a b c : m.R.Word), A.check m a → B.check m b → C.check m c → a ≠ b →
    T.check m (m.R.word [d] ⋄ a ⋄ b ⋄ c)) :
    Provable base (chain [fact A 0,fact B 1,fact C 2,apart] (goal T (raw3 d))) := by
  refine complete ⟨var_cert_wf A _,var_cert_wf B _,var_cert_wf C _,⟨trivial,trivial⟩,raw_cert_wf T (raw3_wf _)⟩ ?_
  intro D nd M hm hi U σ
  let m : Model := ⟨D,M,ringOps hm,hi⟩
  change sat m.M U σ (fact A 0) →
    sat m.M U σ (fact B 1) →
    sat m.M U σ (fact C 2) → sat m.M U σ apart → sat m.M U σ (goal T (raw3 d))
  intro h0 h1 h2 diff
  obtain ⟨a,ha,ra⟩ := (sat_cert_var A m U σ 0).mp h0
  obtain ⟨b,hb,rb⟩ := (sat_cert_var B m U σ 1).mp h1
  obtain ⟨c,hc,rc⟩ := (sat_cert_var C m U σ 2).mp h2
  have ne : a ≠ b := by
    rintro rfl
    exact diff a.code ((ra _).mpr rfl) ((rb _).mpr rfl)
  apply (sat_cert_node T m U σ (Q := fun y => ∃ a b c : m.R.Word, (m.R.word [d] ⋄ a ⋄ b ⋄ c).code = y ∧ U 0 a.code ∧ U 1 b.code ∧ U 2 c.code)
    (fun τ => sat3 m U τ d)).mpr
  refine ⟨_,h m a b c ha hb hc ne,fun y => ?_⟩
  simp [ra.word,rb.word,rc.word,eq_comm (a := y)]
  constructor
  · rintro ⟨_,_,_,e,rfl,rfl,rfl⟩; exact e
  · intro h; exact ⟨_,_,_,h,rfl,rfl,rfl⟩

noncomputable def kind (s : Mode) (j : Bool) :=
  if j then formulaClass s else variableClass s

noncomputable def args (s : Mode) (bs : List Bool) :=
  bs.zipIdx.map (fun j => fact (kind s j.1) j.2)

noncomputable def premises (s : Mode) (d : Tok) :=
  args s (slots d) ++ if d = .bd ∧ s = .bounded then [apart] else []

noncomputable def raw (d : Tok) :=
  match (slots d).length with
  | 1 => raw1 d
  | 2 => raw2 d
  | _ => raw3 d

def Allowed (s : Mode) (d : Tok) := d ∈ formTags ∧ (s = .bounded → d ≠ .all)

theorem parent (hd : Allowed s d) :
    Provable base (chain (premises s d) (goal (formulaClass s) (raw d))) := by
  obtain ⟨hd,ht⟩ := hd
  cases d with
  | tick | v | sep => contradiction
  | zero => exact intro1 (d := .zero) (A := variableClass s) (fun _ _ => typed_zero)
  | neg => exact intro1 (d := .neg) (A := formulaClass s) (fun _ _ => typed_neg)
  | eq =>
    exact intro2 (d := .eq) (A := variableClass s) (B := variableClass s)
      (fun _ _ _ => typed_eq)
  | succ =>
    exact intro2 (d := .succ) (A := variableClass s) (B := variableClass s)
      (fun _ _ _ => typed_succ)
  | le =>
    exact intro2 (d := .le) (A := variableClass s) (B := variableClass s)
      (fun _ _ _ => typed_le)
  | add =>
    exact intro3 (d := .add) (A := variableClass s) (B := variableClass s) (C := variableClass s)
      (fun _ _ _ _ => typed_add)
  | mul =>
    exact intro3 (d := .mul) (A := variableClass s) (B := variableClass s) (C := variableClass s)
      (fun _ _ _ _ => typed_mul)
  | imp =>
    exact intro2 (d := .imp) (A := formulaClass s) (B := formulaClass s)
      (fun _ _ _ => typed_imp)
  | iff =>
    exact intro2 (d := .iff) (A := formulaClass s) (B := formulaClass s)
      (fun _ _ _ => typed_iff)
  | all =>
    exact intro2 (d := .all) (A := variableClass s) (B := formulaClass s)
      (fun _ _ _ => typed_all (fun e => ht e rfl))
  | bd =>
    by_cases e : s = .bounded
    · subst s
      exact introApart (d := .bd) (A := variableClass .bounded) (B := variableClass .bounded)
        (C := formulaClass .bounded) (fun _ _ _ _ h g k ne => typed_bd h g k (fun _ => ne))
    simp only [premises,e,and_false,if_false,List.append_nil]
    exact intro3 (d := .bd) (A := variableClass s) (B := variableClass s)
      (C := formulaClass s) (fun _ _ _ _ h g k => typed_bd h g k (fun he => (e he).elim))

end SIT.NodeCert

import SIT.NodeCert
import SIT.MatrixTyped
import SIT.AuxMP

/-! Uniform positive types for the certificate pass. -/
namespace SIT.NodeCert
open Form Semantics Scan Words
open Scan.Grammar (counts)
open Param (Model)
open MatrixScan
variable {P : Type} {m : Model}

inductive Mode where
  | plain | bounded | absent
  deriving DecidableEq

variable (s : Mode)

noncomputable def test : Fm :=
  match s with
  | .plain => Aux.isForm
  | .bounded => conj Aux.isForm Aux.isBounded
  | .absent => conj Aux.isForm Aux.isAbsent

noncomputable def varTest : Fm :=
  match s with
  | .absent => conj (NameFormulas.name 0) (neg (Numeral.num 0 (pack (varWord 1))))
  | _ => NameFormulas.name 0

def Typed (m : Model) (w : m.R.Word) :=
  counts.form m w ∧ (s = .bounded → Bounded w) ∧ (s = .absent → Absent w)

def Named (m : Model) (w : m.R.Word) :=
  w.isName ∧ (s = .absent → w ≠ m.R.word (varWord 1))

structure Class where
  formula : Fm
  check : Aux.Test
  wf : formula.WF
  sat : ∀ (m : Model) (σ : Val m.D), m.M.sat σ formula ↔ Aux.HasCode check m (σ 0)

noncomputable def formulaClass : Class where
  formula := test s
  check := Typed s
  wf := by
    cases s
    · exact Aux.isForm_wf
    · exact ⟨Aux.isForm_wf,Aux.isBounded_wf⟩
    · exact ⟨Aux.isForm_wf,Aux.isAbsent_wf⟩
  sat m σ := by
    cases s <;> simp only [test,Str.sat_conj,Aux.sat_isForm,Aux.sat_isBounded,
      Aux.sat_isAbsent,Aux.HasCode,Typed]
    · simp
    · constructor
      · rintro ⟨⟨w,h,f⟩,v,e,b⟩
        cases RingOps.Word.code_inj m.ind (e.trans h.symm)
        exact ⟨w,h,f,fun _ => b,by simp⟩
      · rintro ⟨w,h,f,b,_⟩; exact ⟨⟨w,h,f⟩,w,h,b trivial⟩
    · constructor
      · rintro ⟨⟨w,h,f⟩,v,e,b⟩
        cases RingOps.Word.code_inj m.ind (e.trans h.symm)
        exact ⟨w,h,f,by simp,fun _ => b⟩
      · rintro ⟨w,h,f,_,b⟩; exact ⟨⟨w,h,f⟩,w,h,b trivial⟩

noncomputable def variableClass : Class where
  formula := varTest s
  check := Named s
  wf := by
    cases s
    · exact NameFormulas.name_wf 0
    · exact NameFormulas.name_wf 0
    · exact ⟨NameFormulas.name_wf 0,Numeral.wf ..⟩
  sat m σ := by
    cases s <;> simp only [varTest,Str.sat_conj,NameFormulas.sat_name,NameFormulas.IsName,
      Aux.HasCode,Named]
    · simp
    · simp
    change (_ ∧ ¬m.M.sat σ (Numeral.num 0 (pack (varWord 1)))) ↔ _
    rw [m.R.toStandard.num_iff,← m.R.word_code]
    constructor
    · rintro ⟨⟨w,h,f⟩,ne⟩
      exact ⟨w,h,f,fun _ he => ne (h.symm.trans (congrArg _ he))⟩
    · rintro ⟨w,h,f,b⟩
      exact ⟨⟨w,h,f⟩,fun he => b trivial (RingOps.Word.code_inj m.ind (h.trans he))⟩

variable {s}
def Represents (m : Model) (U : m.D → Prop) (w : m.R.Word) :=
  ∀ x, U x ↔ x = w.code

def Has (c : Class) (m : Model) (U : m.D → Prop) :=
  ∃ w, c.check m w ∧ Represents m U w

theorem sat_cert (c : Class) (m : Model) (U : P → m.D → Prop) (σ : Val m.D)
    {p : Nat → Form P} {Q : m.D → Prop}
    (hp : ∀ τ i, Aux.sat m.M U τ (p i) ↔ Q (τ i)) :
    Aux.sat m.M U σ (cert c.formula p) ↔ Has c m Q := by
  simp only [cert,Aux.sat_conj,Aux.sat_ex,Aux.sat,Aux.sat_embed,hp,c.sat,
    Form.eq,Str.atomic,set_self,set_other (by decide : 0 ≠ 2)]
  constructor
  · rintro ⟨⟨x,h⟩,f⟩
    obtain ⟨⟨w,rfl,hw⟩,u⟩ := f x h
    exact ⟨w,hw,fun y => ⟨fun hy => (u y hy).symm,by rintro rfl; exact h⟩⟩
  · rintro ⟨w,hw,r⟩
    refine ⟨⟨_,(r _).mpr rfl⟩,?_⟩
    intro x hx
    rw [(r _).mp hx]
    exact ⟨⟨w,rfl,hw⟩,fun y hy => ((r y).mp hy).symm⟩

theorem sat_cert_var (c : Class) (m : Model) (U : P → m.D → Prop) (σ : Val m.D) (i : P) :
    Aux.sat m.M U σ (cert c.formula (hole i)) ↔ Has c m (U i) :=
  sat_cert c m U σ (fun _ _ => Iff.rfl)

theorem sat_cert_node (c : Class) (m : Model) (U : P → m.D → Prop) (σ : Val m.D)
    {a : Form P} {Q : m.D → Prop} (ha : ∀ τ, Aux.sat m.M U τ a ↔ Q (τ 0)) :
    Aux.sat m.M U σ (cert c.formula ((fol P).atVar 0 a)) ↔ Has c m Q := by
  apply sat_cert
  intro τ i
  unfold Logic.atVar
  split
  · next hi => rw [hi]; exact ha τ
  · next hi =>
    change Aux.sat m.M U τ (all 0 (imp (Form.eq 0 i) a)) ↔ _
    simp [Aux.sat,Form.eq,Str.atomic,ha,hi]

theorem raw_cert_wf {A : Form P} (c : Class) (ha : A.WF) :
    (cert c.formula ((fol P).atVar 0 A)).WF := by
  apply cert_wf c.wf
  intro i
  unfold Logic.atVar
  split
  · exact ha
  · exact ⟨trivial,ha⟩

theorem var_cert_wf (c : Class) (i : P) : (cert c.formula (hole i)).WF :=
  cert_wf c.wf (fun _ => trivial)

theorem Represents.word {Q : m.D → Prop} {w : m.R.Word} (h : Represents m Q w) (x : m.R.Word) :
    Q x.code ↔ x = w :=
  (h _).trans ⟨RingOps.Word.code_inj m.ind,congrArg _⟩

end SIT.NodeCert

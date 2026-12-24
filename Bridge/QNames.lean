import Bridge.NodeTests
import SIT.SharpNameProof

/-!
# Singleton certificates for the interpreted unary variable names
-/
namespace SIT.Sharp.Recast.QNames
open Form Semantics Words
export FragName.Templates (headers initialBody word_wrap atArg wrapped base wrap_wf)
noncomputable section
variable [View]

def name : Fm := Node.isName.body
def digit (b : Bool) : Fm := View.guard [0,2] (FragName.digit b)
theorem name_wf : name.WF := Node.isName.wf
theorem digit_wf (b : Bool) : (digit b).WF :=
  View.wf _ _ (FragName.digit_wf _)
theorem digit_fresh (b : Bool) {i : Nat} (hi : i ≠ 2) (hj : i ≠ 0) :
    (digit b).Fresh i :=
  View.fresh _ _ _ (by simp [hi,hj]) (FragName.digit_fresh _ hi hj)

abbrev F := Form Bool
abbrev Family := Nat → F

noncomputable def zeroTest (z : Bool) : F :=
  if z then (Numeral.num 0 17).embed else (Numeral.num 0 17).embed.neg

noncomputable def cert (z : Bool) (p : Family) : F :=
  conj (ex 0 (p 0)) (all 0 (imp (p 0)
    (conj (name).embed (conj (zeroTest z) (all 2 (imp (p 2) (Form.eq 0 2)))))))

def apart (p q : Family) : F := all 0 (imp (p 0) (neg (q 0)))

noncomputable def raw (i b : Bool) : F :=
  ex 2 (conj (digit b).embed (hole i 2))

def arg (A : F) := (fol Bool).atVar 0 A

theorem cert_wf (z : Bool) {p : Family} (hw : ∀ i, (p i).WF) : (cert z p).WF := by
  have hz : (zeroTest z).WF := by
    cases z <;> exact (Aux.wf_embed _).mpr (Numeral.wf ..)
  exact ⟨hw 0,hw 0,(Aux.wf_embed _).mpr (name_wf),hz,hw 2,trivial⟩

theorem raw_wf (i b : Bool) : (raw i b).WF :=
  ⟨(Aux.wf_embed _).mpr (digit_wf _),trivial⟩

omit [View] in
theorem arg_wf {A : F} (h : A.WF) (i : Nat) : (arg A i).WF := by
  unfold arg Logic.atVar
  split
  · exact h
  · exact ⟨trivial,h⟩

noncomputable def advance (z b : Bool) :=
  imp (cert z (hole false)) (cert (z && !b) (arg (raw false b)))

noncomputable def unequal (b c : Bool) :=
  apart (arg (raw false b)) (arg (raw true c))

def differing := apart (hole false) (hole true)

noncomputable def opposite (z : Bool) :=
  imp (cert z (hole false)) (imp (cert (!z) (hole true)) differing)

omit [View] in
private theorem embed_fresh {A : Fm} {x : Nat} (h : A.Fresh x) :
    (A.embed : F).Fresh x := by
  unfold embed
  induction A with
  | atom => exact h
  | hole i _ => cases i
  | neg _ ih => exact ih h
  | iff _ _ ia ib | imp _ _ ia ib => exact ⟨ia h.1,ib h.2⟩
  | all _ _ ih => exact Or.imp_right ih h
  | bd _ _ _ ih => exact ⟨h.1,Or.imp_right ih h.2⟩

theorem raw_fresh {x : Nat} (hx : x ≠ 0) (i b : Bool) : (raw i b).Fresh x := by
  by_cases h : x = 2
  · exact Or.inl h
  exact Or.inr ⟨embed_fresh (digit_fresh _ h hx),h⟩

def prev (W : List Nat) (i : Bool) := (fol Bool).prefix W (hole i 0)

noncomputable def body (W : List Nat) (i b : Bool) :=
  (fol Bool).prefix W ((raw i b).subst (SIT.pass W 0))

noncomputable def certified (W : List Nat) (i z : Bool) :=
  cert z (arg (prev W i))

noncomputable def advanced (W : List Nat) (z b : Bool) :=
  cert (z && !b) (arg (body W false b))

noncomputable def disjoint (W : List Nat) (b c : Bool) :=
  apart (arg (body W false b)) (arg (body W true c))

def different (W : List Nat) :=
  apart (arg (prev W false)) (arg (prev W true))

def part (W : List Nat) (b : Bool) : List Tok :=
  [.neg,.all] ++ varWord 2 ++ [.neg,.neg,.imp] ++
    word (digit b) ++ [.neg,.all] ++ varWord 0 ++ [.imp] ++ word (Form.eq 0 2) ++ headers W

noncomputable def initial (W : List Nat) : Fm :=
  let A := base W
  conj (ex 0 A) (all 0 (imp A (conj (name)
    (conj (Numeral.num 0 17) (all 2 (imp (atArg A 2) (Form.eq 0 2)))))))
def Library (W : List Nat) :=
  (∀ z b, UniformProof (imp (certified W false z) (advanced W z b))) ∧
  (∀ z, UniformProof
    (imp (certified W false z) (imp (certified W true (!z)) (different W)))) ∧
  (∀ b c, b ≠ c → UniformProof (disjoint W b c)) ∧
  (∀ b, UniformProof (imp (different W) (disjoint W b b)))

def step (W : List Nat) (b : Bool) (A : Fm) :=
  wrapped W (ex 2 (conj (digit b) (atArg A 2)))

def desc (W : List Nat) : Names.Graph → Fm
  | .zero => base W
  | .digit b g => step W b (desc W g)

def headPart (W : List Nat) (b : Bool) : List Tok :=
  headers W ++ [.neg,.all] ++ varWord 2 ++ [.neg,.neg,.imp] ++
    word (digit b) ++ [.neg,.all] ++ varWord 0 ++ [.imp] ++ word (Form.eq 0 2)

theorem word_step (W : List Nat) (b : Bool) (A : Fm) :
    word (step W b A) = headPart W b ++ word A := by
  rw [step,word_wrap]
  change headers W ++ word (ex 2 (conj (digit b)
    (all 0 (imp (Form.eq 0 2) A)))) = _
  simp [ex,conj,word,headPart,List.append_assoc]

theorem desc_wf (W : List Nat) (g : Names.Graph) : (desc W g).WF := by
  induction g with
  | zero => exact wrap_wf W (Numeral.wf _ _)
  | digit b g ih =>
    rw [desc,step]
    exact wrap_wf W ⟨digit_wf _,trivial,ih⟩
def literalStatement (W : List Nat) (i : Nat) : Fm :=
  all 0 (imp (desc W (Names.encode i)) (Numeral.num 0 (pack (varWord i))))

omit [View] in
theorem sat_wrap {W : List Nat} (hW : 0 ∉ W) {A : Fm} {m : Outside} {v : m.D}
    (h : ∀ σ, m.M.sat σ A ↔ σ 0 = v) (σ : Val m.D) :
    m.M.sat σ (wrapped W A) ↔ σ 0 = v := by
  induction W generalizing σ with
  | nil => exact h σ
  | cons i is ih =>
    simp only [List.mem_cons,not_or] at hW
    change m.M.sat σ (all i (wrapped is A)) ↔ _
    rw [Str.sat]
    simp only [ih hW.2,set_other hW.1]
    exact ⟨fun h' => h' v,fun e _ => e⟩

omit [View] in
theorem sat_arg2 {A : Fm} {m : Outside} {v : m.D}
    (h : ∀ σ, m.M.sat σ A ↔ σ 0 = v) (σ : Val m.D) :
    m.M.sat σ (atArg A 2) ↔ σ 2 = v := by
  change m.M.sat σ (all 0 (imp (Form.eq 0 2) A)) ↔ _
  simp [Str.sat,Form.eq,Str.atomic,h]

end
end SIT.Sharp.Recast.QNames

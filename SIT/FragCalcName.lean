import SIT.FragCalcLibrary
import SIT.FragWordName

/-!
# Arithmetic graphs for the two binary steps on unary names

The formulas use literal arithmetic in the relational language. A unary
name has code 17r where r is a radix place. Its children have codes
17r² and 17r²·16. Only free variables 2 (parent) and 0 (child) occur
in the step formula. The semantic proofs use weak induction alone.
-/
namespace SIT.FragName
open FragModal Semantics RingOps.Word Form Numeral
variable {T : Theory}

def IsName (m : Model T) (n : m.D) : Prop :=
  ∃ x : m.R.Word, x.code = n ∧ x.isName

def Digit (m : Model T) (b : Bool) (n t : m.D) : Prop :=
  ∃ x : m.R.Word, x.code = n ∧ ∃ z : m.R.Word, z.code = t ∧ digitName b x z

def radix : Fm :=
  conj (conj (neg (atom (.zero 3)))
    (all 4 (imp (ex 5 (atom (.mul 4 5 3))) (imp (neg (num 4 1))
      (ex 5 (conj (num 5 2) (ex 6 (atom (.mul 5 6 4)))))))))
    (ex 4 (conj (num 4 1) (ex 5 (conj (num 5 15)
      (ex 6 (ex 7 (conj (atom (.mul 5 6 7)) (atom (.add 4 7 3)))))))))

def rawAt (i : Nat) : Fm := conj radix (ex 7 (conj (num 7 17) (atom (.mul 3 7 i))))

def name : Fm := ex 3 (rawAt 0)

def digit (b : Bool) : Fm :=
  ex 3 (conj (rawAt 2) (ex 4 (conj (num 4 (if b then 16 else 1))
    (ex 5 (conj (atom (.mul 3 4 5)) (atom (.mul 2 5 0)))))))

theorem radix_wf : radix.WF :=
  ⟨⟨trivial,trivial,Numeral.wf ..,Numeral.wf ..,trivial⟩,
    Numeral.wf ..,Numeral.wf ..,trivial,trivial⟩

theorem raw_wf (i : Nat) : (rawAt i).WF := ⟨radix_wf,Numeral.wf ..,trivial⟩
theorem name_wf : name.WF := raw_wf _
theorem digit_wf (b : Bool) : (digit b).WF := ⟨raw_wf _,Numeral.wf ..,trivial,trivial⟩

theorem digit_fresh (b : Bool) {i : Nat} (hi : i ≠ 2) (hj : i ≠ 0) :
    (digit b).Fresh i := by
  by_cases e : i = 3
  · exact Or.inl e
  by_cases f : i = 4
  · subst i
    simp [digit,rawAt,radix,ex,conj,Fresh,Atom.vars,Numeral.fresh]
  by_cases g : i = 5
  · subst i
    simp [digit,rawAt,radix,ex,conj,Fresh,Atom.vars,Numeral.fresh]
  by_cases k : i = 6
  · subst i
    simp [digit,rawAt,radix,ex,conj,Fresh,Atom.vars,Numeral.fresh]
  by_cases l : i = 7
  · subst i
    simp [digit,rawAt,radix,ex,conj,Fresh,Atom.vars,Numeral.fresh]
  simp [digit,rawAt,radix,ex,conj,Fresh,Atom.vars,hi,hj,e,f,g,k,l,Numeral.fresh]

theorem sat_radix (m : Model T) (σ : Val m.D) :
    m.M.sat σ radix ↔ m.R.Radix (σ 3) := by
  classical
  simp [radix,Str.sat_conj,Str.sat_ex,Str.sat,Str.atomic,Semantics.set,
    m.R.toStandard.num_iff,m.R.zero,m.R.add_iff,m.R.mul_iff,
    RingOps.Radix,RingOps.Pow,RingOps.Dvd,eq_comm]
  intro x _ _
  constructor
  · intro h a d he
    by_cases e : a = m.R.emb 1
    · exact Or.inl e
    · exact Or.inr (h a d he e)
  · intro h a d he hn
    exact (h a d he).resolve_left hn

theorem sat_rawAt (m : Model T) (σ : Val m.D) (i : Nat) (h : i ≠ 7) :
    m.M.sat σ (rawAt i) ↔ m.R.Radix (σ 3) ∧ m.R.mulFn (σ 3) (m.R.emb 17) = σ i := by
  simp [rawAt,Str.sat_conj,sat_radix m,Str.sat_ex,Str.sat,Str.atomic,
    Semantics.set,m.R.toStandard.num_iff,m.R.mul_iff,h]

variable (hp : T.Positive)
include hp

theorem sat_name (m : Model T) (σ : Val m.D) :
    m.M.sat σ name ↔ IsName m (σ 0) := by
  simp only [name, Str.sat_ex,sat_rawAt m _ _ (by decide : 0 ≠ 7),set_self,
    set_other (by decide : 0 ≠ 3)]
  constructor
  · rintro ⟨r,hr,e⟩
    have hv := FragWord.Word.mkName_name (m.weak hp) r hr
    exact ⟨_,hv.code_raw.trans e,hv⟩
  · rintro ⟨x,e,hx⟩
    exact ⟨x.raw, FragWord.Word.isName.radix_raw (m.weak hp) hx, hx.code_raw.symm.trans e⟩

theorem sat_digit (m : Model T) (σ : Val m.D) (b : Bool) :
    m.M.sat σ (digit b) ↔ Digit m b (σ 2) (σ 0) := by
  simp [digit,Str.sat_ex,Str.sat_conj,sat_rawAt m _ _ (by decide : 2 ≠ 7),
    Str.sat,Str.atomic,Semantics.set,m.R.toStandard.num_iff,m.R.mul_iff]
  have factor (x : m.R.Word) (hx : x.isName) :
      m.R.mulFn x.raw (m.R.emb (if b then 16 else 1)) = x.nameFactor b := by
    cases b
    · exact m.R.mul_one _
    · exact hx
  constructor
  · rintro ⟨r,⟨hr,e⟩,eq⟩
    let x := FragWord.Word.mkName (m.weak hp) r hr
    have hx : x.isName := rfl
    have ex : x.code = σ 2 := hx.code_raw.trans e
    obtain ⟨z,hz⟩ := FragWord.Word.digitName.total (m.weak hp) hx b
    refine ⟨x,ex,z,?_,hz⟩
    rw [hz.code,← factor x hx,ex]
    exact eq
  · rintro ⟨x,e,z,g,hz⟩
    refine ⟨x.raw,⟨FragWord.Word.isName.radix_raw (m.weak hp) hz.1,hz.1.code_raw.symm.trans e⟩,?_⟩
    rw [factor x hz.1,← e,← hz.code,g]

variable {m : Model T} {a d v t : m.D} {b c : Bool}

theorem isName_code (x : m.R.Word) : IsName m x.code ↔ x.isName := by
  constructor
  · rintro ⟨y,e,h⟩
    exact (FragWord.Word.code_inj (m.weak hp) e) ▸ h
  · intro h
    exact ⟨x,rfl,h⟩

theorem digit_code (x z : m.R.Word) : Digit m b x.code z.code ↔ digitName b x z := by
  constructor
  · rintro ⟨y,e,u,f,h⟩
    rw [FragWord.Word.code_inj (m.weak hp) e,FragWord.Word.code_inj (m.weak hp) f] at h
    exact h
  · intro h
    exact ⟨x,rfl,z,rfl,h⟩

theorem IsName.total (ha : IsName m a) (b : Bool) : ∃ d, Digit m b a d := by
  obtain ⟨x,rfl,hx⟩ := ha
  obtain ⟨z,hz⟩ := FragWord.Word.digitName.total (m.weak hp) hx b
  exact ⟨z.code,(digit_code hp x z).mpr hz⟩

omit hp in
theorem Digit.typed (h : Digit m b a d) : IsName m d := by
  obtain ⟨_,_,z,e,hz⟩ := h
  exact ⟨z,e,hz.2.1⟩

theorem Digit.unique (h : Digit m b a d) (k : Digit m b a t) : d = t := by
  obtain ⟨x,rfl,z,rfl,hz⟩ := h
  obtain ⟨y,ey,u,rfl,hu⟩ := k
  rw [FragWord.Word.code_inj (m.weak hp) ey] at hu
  rw [hz.unique hu]

theorem Digit.injective (h : Digit m b a d) (k : Digit m c v d) : a = v ∧ b = c := by
  obtain ⟨x,rfl,z,rfl,hz⟩ := h
  obtain ⟨y,rfl,u,eu,hu⟩ := k
  rw [FragWord.Word.code_inj (m.weak hp) eu] at hu
  obtain ⟨e,f⟩ := FragWord.Word.digitName.injective (m.weak hp) hz hu
  exact ⟨congrArg code e,f⟩

theorem Digit.standard (m : Model T) (b : Bool) (i : Nat) :
    Digit m b (m.R.emb (Words.pack (Words.varWord i)))
      (m.R.emb (Words.pack (Words.varWord (2*i+b.toNat)))) := by
  rw [← m.R.word_code,← m.R.word_code,digit_code hp]
  exact FragWord.Word.digitName.standard (m.weak hp) m.R b i

theorem IsName.standard (m : Model T) (i : Nat) :
    IsName m (m.R.emb (Words.pack (Words.varWord i))) := by
  rw [← m.R.word_code,isName_code hp]
  exact FragWord.Word.var_name (m.weak hp) m.R i

end SIT.FragName

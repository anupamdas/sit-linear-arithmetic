import Bridge.QNames

/-!
# Binary name steps in a definable copy of the stronger arithmetic
-/
namespace SIT.Sharp.Recast.NameProof
open QNames Semantics Form
noncomputable section
variable [View]

def IsName (m : Outside) (x : m.D) : Prop :=
  ∃ w : m.J.R.Word, m.v w.code = x ∧ w.isName

def Digit (m : Outside) (b : Bool) (x y : m.D) : Prop :=
  ∃ a d, m.v a = x ∧ m.v d = y ∧ FragName.Digit m.J.target b a d

def State (m : Outside) (z : Bool) (p : m.D → Prop) :=
  (∃ a, p a) ∧ ∀ a, p a →
    IsName m a ∧ (a = m.v (m.J.R.emb 17) ↔ z = true) ∧ ∀ u, p u → a = u

def Next (m : Outside) (b : Bool) (p : m.D → Prop) (x : m.D) :=
  ∃ a, Digit m b a x ∧ p a

theorem sat_name (m : Outside) (σ : Val m.D) :
    m.M.sat σ name ↔ IsName m (σ 0) :=
  Node.isName.sat m σ

theorem sat_digit (m : Outside) (σ : Val m.D) (b : Bool) :
    m.M.sat σ (digit b) ↔ Digit m b (σ 2) (σ 0) := by
  have fr : ∀ j, j ∉ [0,2] → (FragName.digit b).Fresh j := by
    intro j h
    simp at h
    exact FragName.digit_fresh _ h.2 h.1
  rw [digit,View.sat m _ _ (FragName.digit_wf _) fr]
  exact ⟨fun ⟨τ,e,h⟩ => ⟨_,_,e 2 (by decide),e 0 (by decide),(Sharp.NameProof.sat_digit m.J.target τ b).mp h⟩,
    fun ⟨a,d,e,f,h⟩ => ⟨fun i => if i=2 then a else d,by simp [e,f],(Sharp.NameProof.sat_digit m.J.target _ b).mpr h⟩⟩

theorem sat_zeroTest (m : Outside) (U : Bool → m.D → Prop) (z : Bool) (σ : Val m.D) :
    Aux.sat m.M U σ (zeroTest z) ↔ (σ 0 = m.v (m.J.R.emb 17) ↔ z = true) := by
  cases z <;> simp [zeroTest,Aux.sat,m.num_iff]

omit [View] in
theorem sat_apart (m : Outside) (U : Bool → m.D → Prop) (σ : Val m.D)
    {p q : m.D → Prop} {A B : QNames.Family} (ha : ∀ σ j, Aux.sat m.M U σ (A j) ↔ p (σ j))
    (hq : ∀ σ j, Aux.sat m.M U σ (B j) ↔ q (σ j)) :
    Aux.sat m.M U σ (apart A B) ↔ ∀ x, p x → ¬q x := by
  simp only [apart,Aux.sat,ha,hq,set_self]

variable {m : Outside} {a d v t : m.D} {b c : Bool}

theorem isName_code (x : m.J.R.Word) : IsName m (m.v x.code) ↔ x.isName :=
  ⟨fun ⟨_,e,h⟩ => m.winj e ▸ h,fun h => ⟨_,rfl,h⟩⟩

theorem name_total (ha : IsName m a) (b : Bool) : ∃ d, Digit m b a d := by
  obtain ⟨x,rfl,hx⟩ := ha
  obtain ⟨d,u⟩ := Sharp.NameProof.name_total (m := m.J.target)
    ((Sharp.NameProof.isName_code x).mpr hx) b
  exact ⟨_,_,_,rfl,rfl,u⟩

theorem typed (h : Digit m b a d) : IsName m d := by
  obtain ⟨_,_,_,rfl,x,rfl,y,rfl,k⟩ := h
  exact ⟨y,rfl,k.2.1⟩

theorem digit_unique (h : Digit m b a d) (k : Digit m b a t) : d = t := by
  obtain ⟨x,y,rfl,rfl,h⟩ := h
  obtain ⟨u,w,e,rfl,k⟩ := k
  rw [m.inj e] at k
  exact congrArg _ (Sharp.NameProof.digit_unique h k)

theorem digit_injective (h : Digit m b a d) (k : Digit m c v d) : a = v ∧ b = c := by
  obtain ⟨x,y,rfl,rfl,h⟩ := h
  obtain ⟨u,w,rfl,e,k⟩ := k
  rw [m.inj e] at k
  obtain ⟨eq,bit⟩ := Sharp.NameProof.digit_injective h k
  exact ⟨congrArg _ eq,bit⟩

theorem digit_standard (m : Outside) (b : Bool) (i : Nat) :
    Digit m b (m.v (m.J.R.emb (Words.pack (Words.varWord i))))
      (m.v (m.J.R.emb (Words.pack (Words.varWord (2*i+b.toNat))))) :=
  ⟨_,_,rfl,rfl,Sharp.NameProof.digit_standard m.J.target b i⟩

theorem name_standard (m : Outside) (i : Nat) :
    IsName m (m.v (m.J.R.emb (Words.pack (Words.varWord i)))) :=
  ⟨_,congrArg _ (m.J.R.word_code _),FragWord.Word.var_name m.J.ind m.J.R i⟩

end
end SIT.Sharp.Recast.NameProof


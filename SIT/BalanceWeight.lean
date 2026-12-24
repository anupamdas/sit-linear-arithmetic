import SIT.Balance
import SIT.BalanceMin
import SIT.ScanDef
import SIT.ScanSizeDef

/-!
# Balance tests for the actual token alphabet

The positive weight is the product of two tallies, for arity at least
two and for arity three. The negative weight counts variable terminators.
Separators are excluded by cleanliness. The tests do not accept a
malformed token as a constructor. Checking token types and argument
sorts remains a separate operation.
-/

namespace SIT.Scan
open Param (Model Ctx WFun Fun)
open Semantics.RingOps UniformB Words

/-- Laws of a bounded tally on clean words, including its graph at
any sufficiently large external parameter. -/
structure Counter (H : Test) where
  get : ∀ m : Model, m.R.Word → m.R.Word
  nil : ∀ m, (get m (m.R.stream m.ind).empty).scale = m.R.emb 1
  cat : ∀ {m : Model} {x y}, (m.R.stream m.ind).clean x → (m.R.stream m.ind).clean y →
    (get m (x ⋄ y)).scale = m.R.mulFn (get m x).scale (get m y).scale
  one : ∀ {m : Model} {d : m.R.Word}, One d → (m.R.stream m.ind).clean d →
    (get m d).scale = m.R.emb (16 ^ bit (H m d))
  bound : ∀ {m : Model} {x}, (m.R.stream m.ind).clean x → m.M.le (get m x).scale (cap x)
  graph : ∀ {Γ : Ctx} {x k : WFun Γ} {n : Fun Γ}, WNum Γ x → WNum Γ k → Num Γ n →
    Constants Γ → Pred Γ (fun m i => (m.R.stream m.ind).clean (x m i) ∧
      m.M.le (cap (x m i)) (n m i) ∧ get m (x m i) = k m i)

namespace Grammar
variable {m : Model}

def atLeastTwo : List Tok := [.eq,.succ,.add,.mul,.le,.imp,.iff,.all,.bd]
def three : List Tok := [.add,.mul,.bd]
def leaf : List Tok := [.v]

def hasTag (ts : List Tok) : Test := fun m d => ∃ t ∈ ts, d.raw = m.R.emb (digit t)

theorem hasTag_def (ts : List Tok) : TestDef (hasTag ts) := by
  intro Γ a c ha
  induction ts with
  | nil =>
    exact ((ha.raw.eq ha.raw).neg).congr (by simp [hasTag])
  | cons t ts ih =>
    exact ((ha.raw.eqEmb c (digit t)).or ih).congr (by simp [hasTag])

theorem hasTag_iff (ts : List Tok) (t : Tok) :
    hasTag ts m (m.R.word [t]) ↔ t ∈ ts := by
  constructor
  · rintro ⟨u,h,e⟩
    have eq : t = u := digit_inj (m.R.inj e)
    exact eq.symm ▸ h
  · exact fun h => ⟨t,h,rfl⟩

structure Tallies where
  binary : Counter (hasTag atLeastTwo)
  ternary : Counter (hasTag three)
  terminal : Counter (hasTag leaf)

namespace Tallies
variable (T : Tallies)

def weight (m : Model) : Weight m where
  pos x := m.R.mulFn (T.binary.get m x).scale (T.ternary.get m x).scale
  neg x := (T.terminal.get m x).scale
  pos_radix := fun _ => m.R.radix_mul m.ind (Word.radix _) (Word.radix _)
  neg_radix := fun _ => Word.radix _
  pos_empty := by rw [T.binary.nil,T.ternary.nil,m.R.one_mul]
  neg_empty := T.terminal.nil _
  pos_cat := by
    intro x y hx hy
    rw [T.binary.cat hx hy,T.ternary.cat hx hy,m.R.mul_assoc,
      ← m.R.mul_assoc (T.binary.get m y).scale,m.R.mul_comm (T.binary.get m y).scale,
      m.R.mul_assoc,m.R.mul_assoc]
  neg_cat := T.terminal.cat

theorem arity (t : Tok) (ht : t ≠ .sep) :
    (T.weight m).Arity (m.R.word [t]) (Balance.arity t) := by
  have hc := m.R.token_clean m.ind ht
  have ho : One (m.R.word [t]) := rfl
  refine ⟨ho,hc,?_⟩
  simp only [weight,T.binary.one ho hc,T.ternary.one ho hc,T.terminal.one ho hc,
    m.R.mul_emb,hasTag_iff]
  apply congrArg m.R.emb
  cases t <;> simp [bit,three,leaf,atLeastTwo,Balance.arity] at ht ⊢

theorem unitDrop (m : Model) : (T.weight m).UnitDrop := by
  intro r hr hc
  simp only [weight,T.terminal.one hr hc]
  have pos : m.M.le (m.R.emb 1) ((T.weight m).pos r) :=
    (m.R.one_le_iff _).mpr ((T.weight m).pos_radix hc).1.1
  have le := m.R.mul_le_mul_right (m.R.emb 16) pos
  rw [m.R.one_mul] at le
  refine m.R.trans ((m.R.le _ 16).mpr ?_) le
  rcases bit_cases (hasTag leaf m r) with h|h <;> rw [h] <;> decide

def trial (m : Model) (n : m.D) (x : m.R.Word) : Prop :=
  (m.R.stream m.ind).clean x ∧ m.M.le (cap x) n

def negative (m : Model) (n : m.D) (x : m.R.Word) : Prop :=
  trial m n x ∧ m.R.LT ((T.weight m).pos x) ((T.weight m).neg x)

def ends (m : Model) (n : m.D) (x : m.R.Word) : Prop :=
  trial m n x ∧ (T.weight m).neg x = m.R.mulFn ((T.weight m).pos x) (m.R.emb 16)

def tree (m : Model) (n : m.D) (x : m.R.Word) : Prop :=
  m.M.le (cap x) n ∧ (T.weight m).Tree x

theorem observe (F : ∀ s : Model, s.D → s.D → s.D → Prop)
    (d : ∀ {Γ : Ctx} {u v w : Fun Γ}, Constants Γ → Num Γ u → Num Γ v → Num Γ w →
      Pred Γ (fun s i => F s (u s i) (v s i) (w s i))) :
    Weight.DropDef (fun s n x => trial s n x ∧ F s
      (T.binary.get s x).scale (T.ternary.get s x).scale (T.terminal.get s x).scale) := by
  intro Γ n x c hn hx
  refine Pred.congr (Pred.exWord3 c hn
    (q := fun s i u v w => (trial s (n s i) (x s i) ∧ T.binary.get s (x s i) = u) ∧
      (trial s (n s i) (x s i) ∧ T.ternary.get s (x s i) = v) ∧
      (trial s (n s i) (x s i) ∧ T.terminal.get s (x s i) = w) ∧
      F s u.scale v.scale w.scale) ?_) ?_
  · intro Δ ρ e u v w hu hv hw
    have g {H} (C : Counter H) {a : WFun Δ} (ha : WNum Δ a) :
        Pred Δ (fun s i => trial s (n s (ρ s i)) (x s (ρ s i)) ∧
          C.get s (x s (ρ s i)) = a s i) :=
      (C.graph (hx.lift e) ha (hn.lift e) (c.lift e)).congr (fun _ _ => and_assoc.symm)
    exact (g T.binary hu).and ((g T.ternary hv).and ((g T.terminal hw).and
      (d (c.lift e) hu.scale hv.scale hw.scale)))
  · intro s i
    constructor
    · rintro ⟨_,_,_,_,_,_,⟨h,rfl⟩,⟨_,rfl⟩,⟨_,rfl⟩,f⟩
      exact ⟨h,f⟩
    · rintro ⟨h,f⟩
      have ub {H} (C : Counter H) := s.R.trans (C.bound h.1) h.2
      exact ⟨_,ub T.binary,_,ub T.ternary,_,ub T.terminal,
        ⟨h,rfl⟩,⟨h,rfl⟩,⟨h,rfl⟩,f⟩

theorem negative_def : Weight.DropDef T.negative := by
  apply T.observe (fun s u v w => s.R.LT (s.R.mulFn u v) w)
  intro Γ u v w _ hu hv hw
  refine Pred.congr (Pred.bex hw (p := fun s i z =>
    s.R.mulFn (u s i) (v s i) = z ∧ s.R.LT z (w s i)) ?_) ?_
  · intro Δ ρ e z hz
    exact ((hu.lift e).mul (hv.lift e) hz).and (hz.lt (hw.lift e))
  · intro s i
    exact ⟨fun ⟨_,_,e,h⟩ => e.symm ▸ h,fun h => ⟨_,s.R.le_of_lt h,rfl,h⟩⟩

theorem ends_def : Weight.DropDef T.ends := by
  apply T.observe (fun s u v w => w = s.R.mulFn (s.R.mulFn u v) (s.R.emb 16))
  intro Γ u v w c hu hv hw
  refine Pred.congr (Pred.bex hw (p := fun s i z =>
    s.R.mulFn (u s i) (v s i) = z ∧ s.R.mulFn z (s.R.emb 16) = w s i) ?_) ?_
  · intro Δ ρ e z hz
    exact ((hu.lift e).mul (hv.lift e) hz).and (hz.mul (c.sixteen.lift e) (hw.lift e))
  · intro s i
    constructor
    · rintro ⟨_,_,rfl,h⟩
      exact h.symm
    · intro he
      exact ⟨_,by rw [he]; exact s.R.le_mul_of_pos_right _ ((s.R.lt_emb 0 16).mpr
        (by decide)),rfl,he.symm⟩

theorem minimum (m : Model) : (T.weight m).Minimum := by
  apply Weight.minimum T.negative_def
  intro w hw
  refine ⟨cap w,?_⟩
  intro p hp
  exact and_iff_right ⟨Weight.clean_pref hw hp,cap_mono hp.le⟩

theorem tree_iff {n : m.D} {x : m.R.Word} :
    T.tree m n x ↔ T.ends m n x ∧
      ∀ p, Pref p x → p ≠ x → ¬ T.negative m n p := by
  constructor
  · rintro ⟨le,h⟩
    refine ⟨⟨⟨h.clean,le⟩,h.sum⟩,?_⟩
    rintro p hp ne ⟨_,lt⟩
    exact lt (h.before_le hp ne)
  · rintro ⟨⟨⟨hc,le⟩,he⟩,h⟩
    refine ⟨le,(Weight.tree_iff _ _).mpr ⟨hc,he,?_⟩⟩
    intro p hp ne
    exact m.R.le_of_not_lt (fun lt => h _ hp ne
      ⟨⟨Weight.clean_pref hc hp,m.R.trans (cap_mono hp.le) le⟩,lt⟩)

theorem tree_def : Weight.DropDef T.tree := by
  intro Γ n x c hn hx
  refine Pred.congr ?_ (fun _ _ => T.tree_iff.symm)
  refine (T.ends_def c hn hx).and ?_
  apply hx.allPref c
  intro Δ ρ e p hp
  exact (hp.eq (hx.lift e)).neg.imp
    (T.negative_def (c.lift e) (hn.lift e) hp).neg

end Tallies
end Grammar
end SIT.Scan

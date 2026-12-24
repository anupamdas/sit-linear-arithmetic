import SIT.Balance
import SIT.FragBalanceMin
import SIT.FragCount
import SIT.FragPosLines

/-!
# Additive arity balances in every positive model

A positive unit is contributed by a token of arity at least two and
another by a token of arity three. The terminator of a variable gives
a negative unit. The definitions inspect all positions, including
nonstandard ones. They do not store the balance of every prefix.
-/
namespace SIT.FragScan.Grammar
open FragTable FragDef Semantics.RingOps Words
noncomputable section
variable {m : Model}

def atLeastTwo : List Tok := [.eq,.succ,.add,.mul,.le,.imp,.iff,.all,.bd]
def three : List Tok := [.add,.mul,.bd]
def leaf : List Tok := [.v]
def hasTag (ts : List Tok) (m : Model) (d : m.R.Word) := ∃ t ∈ ts, d.raw = m.R.emb (digit t)

theorem hasTag_def (ts : List Tok) (m : Model) : FragCount.WTest m.h (hasTag ts m) := by
  intro Γ a ha
  induction ts with
  | nil => exact ((ha.raw.eq ha.raw).neg).congr (by simp [hasTag])
  | cons t ts ih =>
    exact ((ha.raw.eq (Num.emb m.h _ (digit t))).or ih).congr (by simp [hasTag])

theorem hasTag_iff (ts : List Tok) (t : Tok) :
    hasTag ts m (m.R.word [t]) ↔ t ∈ ts := by
  constructor
  · rintro ⟨u,h,e⟩
    have eq : t = u := digit_inj (m.R.inj e)
    exact eq.symm ▸ h
  · exact fun h => ⟨t,h,rfl⟩

structure Tallies where
  count : ∀ m : Model, m.D → (m.D → Prop) → m.D → m.D
  valid : ∀ m, FragCount.Valid m.h (count m)

/-- The actual bounded algorithm, specialized at level one. -/
def tallies : Tallies :=
  ⟨fun m => FragCount.value m.h, fun m => FragCount.valid m.h (Nat.le_refl _)⟩

namespace Tallies
variable (T : Tallies) {Γ : Ctx m.D} {x : WFn m.h Γ}

def tally (ts : List Tok) (m : Model) (a : m.R.Word) :=
  FragCount.wc m.h (T.count m) (Nat.le_refl _) (hasTag ts m) a

theorem nil (ts : List Tok) : T.tally ts m m.stream.empty = m.R.emb 0 :=
  (T.valid m).wc_zero (Nat.le_refl _) _

theorem cat (ts : List Tok) (a b : m.R.Word) : T.tally ts m (a ⋄ b) =
    m.R.addFn (T.tally ts m a) (T.tally ts m b) :=
  (T.valid m).wc_cat (Nat.le_refl _) (hasTag_def ts m) _ _

open Classical in
def bit (P : Prop) := if P then 1 else 0

theorem one (ts : List Tok) {d : m.R.Word} (ho : One d) :
    T.tally ts m d = m.R.emb (bit (hasTag ts m d)) := by
  classical
  unfold tally
  rw [(T.valid m).wc_single (Nat.le_refl _) (hasTag_def ts m) ho]
  by_cases h : hasTag ts m d <;> simp [bit,h]

def weight (m : Model) : Weight m where
  pos x := m.R.addFn (T.tally atLeastTwo m x) (T.tally three m x)
  neg x := T.tally leaf m x
  pos_empty := by rw [T.nil,T.nil,m.R.zero_add]
  neg_empty := T.nil _
  pos_cat := by
    intro x y _ _
    rw [T.cat,T.cat,m.R.add_assoc,
      ← m.R.add_assoc (T.tally atLeastTwo m y),m.R.add_comm (T.tally atLeastTwo m y),
      m.R.add_assoc,m.R.add_assoc]
  neg_cat := fun _ _ => T.cat ..

theorem arity (t : Tok) (ht : t ≠ .sep) :
    (T.weight m).Arity (m.R.word [t]) (Balance.arity t) := by
  have hc := FragWord.token_clean m.R m.ind ht
  have ho : One (m.R.word [t]) := rfl
  refine ⟨ho,hc,?_⟩
  simp only [weight,T.one _ ho,m.R.add_emb,hasTag_iff]
  apply congrArg m.R.emb
  cases t <;> simp [bit,three,leaf,atLeastTwo,Balance.arity] at ht ⊢

theorem unitDrop (m : Model) : (T.weight m).UnitDrop := by
  intro r hr _
  have h : m.M.le ((T.weight m).neg r) (m.R.emb 1) := by
    change m.M.le (T.tally leaf m r) _
    rw [T.one _ hr]
    apply (m.R.le _ _).mpr
    unfold bit
    split <;> decide
  exact m.R.trans h (m.R.le_add_left _ _)

theorem read (ts : List Tok) (hx : WNum m.h Γ x) {A : Γ.X → m.D → Prop}
    (ha : ∀ {Δ : Ctx m.D} {r : Δ.X → Γ.X}, Ext Δ Γ r → ∀ {v : Fn Δ},
      Num m.O Δ v → Both m.O Δ (fun y => A (r y) (v y))) :
    Both m.O Γ (fun y => A y (T.tally ts m (x y))) :=
  (T.valid m).wc_read (Nat.le_refl _) (hasTag_def ts m) hx ha

theorem observe (hx : WNum m.h Γ x) {A : m.D → m.D → Prop}
    (ha : ∀ {Δ : Ctx m.D} {u v : Fn Δ}, Num m.O Δ u → Num m.O Δ v →
      Both m.O Δ (fun y => A (u y) (v y))) :
    Both m.O Γ (fun y => A ((T.weight m).pos (x y)) ((T.weight m).neg (x y))) := by
  apply T.read atLeastTwo hx (A := fun y a =>
    A (m.R.addFn a (T.tally three m (x y))) (T.tally leaf m (x y)))
  intro Δ r e a a'
  apply T.read three (hx.lift e) (A := fun y b =>
    A (m.R.addFn (a y) b) (T.tally leaf m (x (r y))))
  intro Θ s g b b'
  apply T.read leaf (hx.lift (e.comp g)) (A := fun y c => A (m.R.addFn (a (s y)) (b y)) c)
  intro Ξ q j c c'
  exact ha (((a'.lift g).radd m.h b').lift j) c'

theorem negative_def : FragCount.WTest m.h (fun a =>
    m.R.LT ((T.weight m).pos a) ((T.weight m).neg a)) := by
  intro Γ w hw
  exact T.observe hw (A := m.R.LT) (fun a b => a.lt m.h b)

theorem minimum (m : Model) : (T.weight m).Minimum :=
  Weight.minimum T.negative_def

theorem tree_def (hx : WNum m.h Γ x) :
    Both m.O Γ (fun y => (T.weight m).Tree (x y)) := by
  refine Both.congr ?_ (fun _ => (Weight.tree_iff _ _).symm)
  refine (hx.clean (Nat.le_refl _)).and ((T.observe hx
    (A := fun a b => b = m.R.addFn a (m.R.emb 1))
    (fun a b => b.eq (a.radd m.h (Num.emb m.h _ 1)))).and ?_)
  apply hx.allPref
  intro Δ r e p hp
  apply (hp.eq (hx.lift e)).neg.imp
  exact T.observe hp (A := fun a b => m.M.le b a) (fun a b => b.le a)

end Tallies
end
end SIT.FragScan.Grammar

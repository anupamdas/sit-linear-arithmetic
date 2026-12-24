import SIT.FragMask
import SIT.FragTableMark
import SIT.FragCheckDef

/-!
# Two tracks of bits computed from earlier positions

The two tracks will store the positive and negative rank tests. Their
existence needs one level-one induction with two mask witnesses. A
transition can inspect any earlier bits, without a list of prior states.
-/

namespace SIT.FragCheck.Memory
open FragBuss FragDef FragMask FragTable
variable {m : Model} {Γ : Ctx m.D}

abbrev Bits (m : Model) := Bool → m.D → Prop
abbrev Rule (m : Model) := Bool → m.D → Bits m → Prop
def read (m : Model) (p n : m.D) : Bits m :=
  fun b k => bit m.h (if b then p else n) k

def Causal (m : Model) (F : Rule m) :=
  ∀ b k (u v : Bits m), (∀ c j, m.R.LT j k → (u c j ↔ v c j)) → (F b k u ↔ F b k v)

def MatchAt (m : Model) (F : Rule m) (p n j : m.D) : Prop :=
  (bit m.h p j ↔ F true j (read m p n)) ∧ (bit m.h n j ↔ F false j (read m p n))

def Trace (m : Model) (t : m.D) (F : Rule m) (j p n : m.D) :=
  m.O.le (m.O.len p) j ∧ m.O.le (m.O.len n) j ∧
    ∀ k, m.O.le k (m.O.len t) → ¬m.O.le j k → MatchAt m F p n k

def Stage (m : Model) (t : m.D) (F : Rule m) (j : m.D) :=
  m.O.le j (m.O.len t) →
    ∃ p, m.O.le p (m.O.succ (m.O.add t t)) ∧
    ∃ n, m.O.le n (m.O.succ (m.O.add t t)) ∧ Trace m t F j p n

def CanRead (m : Model) (Γ : Ctx m.D) (F : Γ.X → Rule m) :=
  ∀ {Δ : Ctx m.D} {r : Δ.X → Γ.X}, Ext Δ Γ r →
    ∀ {j p n : Fn Δ}, Num m.O Δ j → Num m.O Δ p → Num m.O Δ n →
    ∀ b, Both m.O Δ (fun x => F (r x) b (j x) (read m (p x) (n x)))

variable {t j p n : Fn Γ} {F : Γ.X → Rule m}

theorem trace_def (hf : CanRead m Γ F) (ht : Num m.O Γ t) (hj : Num m.O Γ j)
    (hp : Num m.O Γ p) (hn : Num m.O Γ n) :
    Both m.O Γ (fun x => Trace m (t x) (F x) (j x) (p x) (n x)) := by
  refine (hp.len.le hj).and ((hn.len.le hj).and ?_)
  apply ht.eachPos (F := fun x k => ¬m.O.le (j x) k → MatchAt m (F x) (p x) (n x) k)
  intro Δ r e k hk
  have u := hp.lift e
  have v := hn.lift e
  exact ((hj.lift e).le hk).neg.imp
    ((((u.bit hk m.h (Nat.le_refl _))).iff (hf e hk u v true)).and
      ((v.bit hk m.h (Nat.le_refl _)).iff (hf e hk u v false)))

theorem stage_def (hf : CanRead m Γ F) (ht : Num m.O Γ t) :
    Sig m.O Γ.push (fun y => Stage m (t y.1) (F y.1) y.2) := by
  have u := ht.lift Γ.ext
  have b := (u.add u).succ
  have j := Num.last m.O Γ
  unfold Stage
  refine ((j.le u.len).no.or (b.bind (F := fun y p => ∃ n,
    m.O.le n (m.O.succ (m.O.add (t y.1) (t y.1))) ∧ Trace m (t y.1) (F y.1) y.2 p n) ?_)).congr ?_
  · intro Δ r e p hp
    apply (b.lift e).bind (F := fun y n => Trace m (t (r y).1) (F (r y).1) (r y).2 (p y) n)
    intro Θ s f n hn
    exact (trace_def (m := m) (F := fun x => F (r (s x)).1)
      (fun d => hf ((Γ.ext.comp (e.comp f)).comp d))
      (u.lift (e.comp f)) (j.lift (e.comp f)) (hp.lift f) hn).yes
  · intro x
    by_cases h : m.O.le x.2 (m.O.len (t x.1)) <;> simp [h]

theorem start (m : Model) (t : m.D) (F : Rule m) : Stage m t F m.O.zero := by
  intro _
  have z := m.h.discrete.least
  have l : m.O.le (m.O.len m.O.zero) m.O.zero := by rw [m.h.len_zero]; exact z _
  exact ⟨m.O.zero,z _,m.O.zero,z _,l,l,fun k _ e => (e (z k)).elim⟩

private theorem succ_eq (m : Model) (j : m.D) :
    m.O.succ j = m.R.addFn j (m.R.emb 1) := by rw [m.h.add_eq,m.h.emb_one]; rfl

theorem advance {t j : m.D} {F : Rule m} (hf : Causal m F) (h : Stage m t F j) :
    Stage m t F (m.O.succ j) := by
  intro le
  have a : m.O.le j (m.O.succ j) := by rw [succ_eq]; exact m.R.le_add_right _ _
  obtain ⟨p,bp,n,bn,lp,ln,data⟩ := h (m.R.trans a le)
  let u := read m p n
  have xs : Prefix m.h t (fun k => F true k u) j := fun _ =>
    ⟨p,bp,lp,fun k l e => (data k l e).1⟩
  have ys : Prefix m.h t (fun k => F false k u) j := fun _ =>
    ⟨n,bn,ln,fun k l e => (data k l e).2⟩
  obtain ⟨p',bp',lp',dp⟩ := prefix_step m.h (Nat.le_refl _) xs le
  obtain ⟨n',bn',ln',dn⟩ := prefix_step m.h (Nat.le_refl _) ys le
  refine ⟨p',bp',n',bn',lp',ln',?_⟩
  intro k l e
  have kj := (m.R.lt_succ_iff k j).mp (by rw [← succ_eq]; exact e)
  have agree (b : Bool) (r : m.D) (hr : m.R.LT r k) : u b r ↔ read m p' n' b r := by
    have d := m.R.lt_of_lt_of_le hr kj
    have g := m.R.trans (m.R.le_of_lt hr) l
    have d' := m.R.lt_of_lt_of_le d a
    cases b
    · exact (data r g d).2.trans (dn r g d').symm
    · exact (data r g d).1.trans (dp r g d').symm
  exact ⟨(dp k l e).trans (hf true k _ _ agree),(dn k l e).trans (hf false k _ _ agree)⟩

theorem total {σ : Semantics.Val m.D} {x : Γ.X} (hx : Γ.sat σ x)
    (hf : CanRead m Γ F) (ht : Num m.O Γ t) (causal : Causal m (F x)) :
    ∃ p, m.O.le p (m.O.succ (m.O.add (t x) (t x))) ∧
    ∃ n, m.O.le n (m.O.succ (m.O.add (t x) (t x))) ∧
      Trace m (t x) (F x) (m.O.len (t x)) p n :=
  FragDef.induct m.h (Nat.le_refl _) hx (F := fun y => Stage m (t y) (F y))
    (stage_def hf ht) (start _ _ _) (fun _ => advance causal) _ (m.R.refl _)

end SIT.FragCheck.Memory

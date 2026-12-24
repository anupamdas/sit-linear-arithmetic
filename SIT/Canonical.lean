import SIT.Atomic
import SIT.Rich
import SIT.Henkin
import SIT.Validity

namespace SIT.Canon
open Semantics Form
variable {b : List Fm} {w u : World b} {x y : Nat} {D : Type}
    {M : Str D} {σ : Val D}

structure Matches (M : Str D) (σ : Val D) (w : World b) : Prop where
  atom : ∀ a, w.holds (.atom a) ↔ M.atomic σ a
  onto : ∀ d, ∃ i, σ i = d

def World.row (w : World b) (i j : Nat) := w.holds (Form.eq i j)
def World.Dom (w : World b) := { f : Nat → Prop // ∃ i, w.row i = f }
def World.name (w : World b) (i : Nat) : w.Dom := ⟨w.row i, i, rfl⟩

instance (w : World b) : Nonempty w.Dom := ⟨w.name 0⟩

theorem World.eq_name (w : World b) (i j : Nat) :
    w.holds (Form.eq i j) ↔ w.name i = w.name j := by
  constructor
  · intro h
    apply Subtype.ext
    funext k
    apply propext
    have hs := w.mp (w.ax (.eqSymm _ _)) h
    exact ⟨fun hk => w.mp (w.mp (w.ax (.eqTrans _ _ _)) hs) hk,
      fun hk => w.mp (w.mp (w.ax (.eqTrans _ _ _)) h) hk⟩
  · intro h
    have h' := congrArg (fun z : w.Dom => z.val j) h
    exact Eq.mpr h' (w.ax (.eqRefl j))

noncomputable def World.rep (w : World b) (d : w.Dom) : Nat :=
  Classical.choose d.property

theorem World.rep_eq (w : World b) (d : w.Dom) : w.name (w.rep d) = d :=
  Subtype.ext (Classical.choose_spec d.property)

noncomputable def World.model (w : World b) : Str w.Dom where
  zero d := w.holds (.atom (.zero (w.rep d)))
  succ d e := w.holds (.atom (.succ (w.rep d) (w.rep e)))
  add d e f := w.holds (.atom (.add (w.rep d) (w.rep e) (w.rep f)))
  mul d e f := w.holds (.atom (.mul (w.rep d) (w.rep e) (w.rep f)))
  le d e := w.holds (.atom (.le (w.rep d) (w.rep e)))

theorem World.matches_model (w : World b) : Matches w.model w.name w := by
  refine ⟨fun a => ?_, fun d => ⟨w.rep d,w.rep_eq d⟩⟩
  have h := (w.rename_iff a (fun i => w.rep (w.name i))
    (fun i => (w.eq_name i _).mpr (w.rep_eq (w.name i)).symm)).symm
  cases a with
  | eq i j => exact w.eq_name i j
  | _ => exact h

theorem Matches.spare (m : Matches M σ w) (h : Rich w) (d : D) (x : Nat) :
    ∃ y, x ≠ y ∧ σ y = d := by
  obtain ⟨i,hi⟩ := m.onto d
  obtain ⟨y,hy,e⟩ := h.aliases i [x]
  have he : σ i = σ y := (m.atom (.eq i y)).mp e
  exact ⟨y,fun eq => hy (by simp [eq]),he.symm.trans hi⟩

theorem Matches.update (m : Matches M σ w) (h : Rich w)
    (r : Rel x w u) (hne : x ≠ y) (e : u.holds (Form.eq x y)) :
    Matches M (set σ x (σ y)) u := by
  constructor
  · intro a
    let f := fun i => if i = x then y else i
    have hf (i : Nat) : u.holds (Form.eq i (f i)) := by
      by_cases hi : i = x
      · simpa [f,hi] using e
      · simpa [f,hi] using u.ax (.eqRefl i)
    have fresh : (Form.atom (rename f a) : Fm).Fresh x := by
      change x ∉ (rename f a).vars
      rw [vars_rename]
      intro hx
      obtain ⟨i,_,hi⟩ := List.mem_map.mp hx
      simp only [f] at hi
      split at hi
      · exact hne hi.symm
      · contradiction
    have hset : (fun i => σ (f i)) = set σ x (σ y) := by
      funext i
      unfold f Semantics.set
      split <;> rfl
    rw [← u.rename_iff a f hf, ← r.preserve (by trivial) fresh, m.atom, atomic_rename, hset]
  · intro d
    obtain ⟨i,hi,he⟩ := m.spare h d x
    exact ⟨i,by simp [hi.symm,he]⟩

theorem Matches.quantifier (m : Matches M σ w) (h : Rich w)
    (i : Nat) (a : Fm) (hw : a.WF) (P : Val D → Prop)
    (ih : ∀ {τ : Val D} {v : World b}, Matches M τ v → Rich v → (v.holds a ↔ P τ)) :
    w.holds (.all i a) ↔ ∀ d, P (set σ i d) := by
  constructor
  · intro ha d
    obtain ⟨j,hn,rfl⟩ := m.spare h d i
    obtain ⟨v,r,hv⟩ := (w.ex_iff _ _).mp (w.ax (.den i j hn))
    exact (ih (m.update h r hn hv) (h.update r hn hv)).mp (r _ ha)
  · intro hs
    apply Classical.byContradiction
    intro hn
    have hex : w.holds (ex i (neg a)) := by
      rw [w.ex_iff]
      have hu := (not_congr (w.all_iff i a)).mp hn
      obtain ⟨v,hv⟩ := Classical.not_forall.mp hu
      have ⟨r,hno⟩ := Classical.not_imp.mp hv
      exact ⟨v,r,(v.neg _).mpr hno⟩
    obtain ⟨j,hj,he⟩ := h i (neg a) hw hex [i]
    obtain ⟨v,r,hv⟩ := (w.ex_iff _ _).mp he
    obtain ⟨e,hno⟩ := (v.conj_iff _ _).mp hv
    have ne : i ≠ j := fun hij => hj (by simp [hij])
    exact (v.neg _).mp hno ((ih (m.update h r ne e) (h.update r ne e)).mpr (hs _))

theorem Matches.truth (m : Matches M σ w) (h : Rich w)
    (a : Fm) (ha : a.WF) : w.holds a ↔ M.sat σ a := by
  induction a generalizing w σ with
  | atom a => exact m.atom a
  | hole i => cases i
  | imp a c ia ic =>
    rw [w.imp, Str.sat, ia m h ha.1, ic m h ha.2]
  | neg a ia =>
    rw [w.neg, Str.sat, ia m h ha]
  | iff a c ia ic =>
    rw [w.iff_iff, Str.sat, ia m h ha.1, ic m h ha.2]
  | all i a ia =>
    exact m.quantifier h i a ha (fun τ => M.sat τ a) (fun r s => ia r s ha)
  | bd i j a ia =>
    have he := (w.iff_iff _ _).mp (w.ax (.bd i j a ha.1))
    rw [he, Str.sat]
    have ht := m.quantifier h i (imp (.atom (.le i j)) a)
      ⟨True.intro,ha.2⟩ (fun τ => M.le (τ i) (τ j) → M.sat τ a) (by
        intro τ v r s
        rw [v.imp, r.atom, ia r s ha.2]
        rfl)
    simpa only [set_self] using ht

/-- Completeness in the direction needed for proving Hilbert theorems.
Every structure used in the premise has true equality and satisfies
the entire relational base and each bounded induction instance. -/
theorem complete {a : Fm} (hw : a.WF)
    (sem : ∀ {D : Type} [Nonempty D] (M : Str D), M.Models Arithmetic.base →
      M.Induction → M.Valid a) : Provable Arithmetic.base a := by
  apply Classical.byContradiction
  intro h
  obtain ⟨v,hv,hno⟩ := rich_counter hw h
  have truth : ∀ c : Fm, c.WF → Provable Arithmetic.base c → v.model.sat v.name c :=
    fun c hc ht => (v.matches_model.truth hv c hc).mp (v.thm ht)
  have hm := v.model.base_of_world truth
  have hind := v.model.induction_of_world truth
  exact hno ((v.matches_model.truth hv a hw).mpr (sem v.model hm hind v.name))

end SIT.Canon

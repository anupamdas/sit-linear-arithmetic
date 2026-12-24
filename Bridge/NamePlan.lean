import Bridge.NameAction
import SIT.SharpGridRun

/-! # Name-comparison rows, their uniqueness, and the verification step -/
namespace SIT.Sharp.Recast.Names
variable [View]
open QNames Semantics Words FragDef
noncomputable section
variable {m : World} {W : List Nat} {q x y : m.R.Word}
    {z t b c a : Bool} {Z B R i j u v k s : m.D}

def truth (A : Prop) : Bool := @decide A (Classical.propDecidable A)
omit [View] in
theorem truth_eq (A : Prop) : truth A=true ↔ A := by
  classical
  simp [truth]

omit [View] in
theorem flag_truth (m : World) (i : m.D) : Flag m.O i (truth (i=m.O.zero)) :=
  (truth_eq _).symm

omit [View] in
theorem revealed (m : World) (i k : m.D) :
    m.O.msp i k = Sharp.Names.twice m.O (truth (Bit m.O i k)) (m.O.msp i (m.O.succ k)) := by
  obtain ⟨d,h,e⟩ := Sharp.Names.reveal m.h i k
  have eq := h.trans (truth_eq _).symm
  have t : d=truth (Bit m.O i k) := by
    cases d <;> cases h' : truth (Bit m.O i k) <;> simp_all
  rwa [t] at e

namespace Programs
variable (p : Programs W)

def action (m : World) (i j k : m.D) (x y : m.R.Word) : m.R.Word :=
  let u := m.O.msp i (m.O.succ k)
  let v := m.O.msp j (m.O.succ k)
  p.run (truth (u=m.O.zero)) (truth (v=m.O.zero))
    (truth (Bit m.O i k)) (truth (Bit m.O j k)) (truth (u≠v)) x y

def rows (m : World) (Z B R i j s : m.D) (w : m.R.Word) :=
  (s=m.O.zero ∧ w=p.init m) ∨
  (s≠m.O.zero ∧ ∃ k, m.O.le k (m.O.len (m.O.add i j)) ∧ m.O.add s k=m.O.len (m.O.add i j) ∧
    ∃ x, Raw W m Z B R (m.O.msp i (m.O.succ k)) x ∧
    ∃ y, Raw W m Z B R (m.O.msp j (m.O.succ k)) y ∧ w=p.action m i j k x y)

def State (W : List Nat) (m : World) (Z B R i j s : m.D) (q : m.R.Word) :=
  Good q ∧ ∀ k, m.O.le k (m.O.len (m.O.add i j)) →
    m.O.add s k=m.O.succ (m.O.len (m.O.add i j)) →
    Seen W m Z B R (m.O.msp i k) (m.O.msp j k) q

theorem State.start (W : List Nat) (m : World) (Z B R i j : m.D) :
    State W m Z B R i j m.O.zero m.stream.empty := by
  refine ⟨m.stream.good_empty,?_⟩
  intro k hk e
  rw [m.h.discrete.zero_add] at e
  rw [e] at hk
  exact False.elim (m.h.discrete.succ_gt _ hk)

theorem State.finish (h : State W m Z B R i j (m.O.succ (m.O.len (m.O.add i j))) q) :
    Good q ∧ Seen W m Z B R i j q := by
  have e := h.2 _ (m.h.discrete.least _) (m.h.discrete.add_zero _)
  rw [m.h.toBasic.msp_zero,m.h.toBasic.msp_zero] at e
  exact ⟨h.1,e⟩

omit [View] in
theorem pair_of_row (hs : m.O.le s (m.O.len (m.O.add i j))) :
    ∃ k, m.O.le k (m.O.len (m.O.add i j)) ∧ m.O.add s k=m.O.len (m.O.add i j) := by
  obtain ⟨k,e⟩ := (m.h.discrete.le_iff ..).mp hs
  exact ⟨k,(m.h.discrete.le_iff ..).mpr ⟨s,(m.h.discrete.add_comm ..).trans e⟩,e⟩

structure Ready (m : World) (Z B R i j : m.D) : Prop where
  block : Budget.Block m.h (m.O.len Z) B R
  i : m.O.le (m.O.len i) B
  j : m.O.le (m.O.len j) B

variable (g : Ready m Z B R i j)
include g

omit [View] in
theorem Ready.left (k : m.D) : m.O.le (m.O.len (m.O.msp i k)) B :=
  m.R.trans (m.h.len_mono (msp_le m.h i k)) g.i

omit [View] in
theorem Ready.right (k : m.D) : m.O.le (m.O.len (m.O.msp j k)) B :=
  m.R.trans (m.h.len_mono (msp_le m.h j k)) g.j

theorem total (s : m.D) (hs : m.R.LT s (m.O.succ (m.O.len (m.O.add i j)))) :
    ∃ v, p.rows m Z B R i j s v := by
  by_cases e : s=m.O.zero
  · exact ⟨_,Or.inl ⟨e,rfl⟩⟩
  obtain ⟨k,hk,h⟩ := pair_of_row (m:=m) (le_not_succ m.h hs)
  obtain ⟨x,hx⟩ := Raw.total g.block W (g.left (m.O.succ k))
  obtain ⟨y,hy⟩ := Raw.total g.block W (g.right (m.O.succ k))
  exact ⟨_,Or.inr ⟨e,k,hk,h,x,hx,y,hy,rfl⟩⟩

theorem single {u v : m.R.Word} (h : p.rows m Z B R i j s u)
    (f : p.rows m Z B R i j s v) : u=v := by
  rcases h with ⟨e,rfl⟩ | ⟨ne,k,_,ek,x,hx,y,hy,rfl⟩
  · exact (f.resolve_right (fun t => t.1 e)).2.symm
  obtain ⟨_,l,_,el,x',hx',y',hy',rfl⟩ := f.resolve_left (fun t => ne t.1)
  rw [m.h.discrete.add_comm] at ek el
  obtain rfl := m.h.discrete.add_cancel (ek.trans el.symm)
  rw [hx.unique g.block (g.left _) hx',hy.unique g.block (g.right _) hy']

theorem advance_seen (hq : Good q)
    (h : Seen W m Z B R (m.O.msp i (m.O.succ k)) (m.O.msp j (m.O.succ k)) q)
    (hx : Raw W m Z B R (m.O.msp i (m.O.succ k)) x)
    (hy : Raw W m Z B R (m.O.msp j (m.O.succ k)) y) :
    Good (q ⋄ p.action m i j k x y) ∧
      Seen W m Z B R (m.O.msp i k) (m.O.msp j k) (q ⋄ p.action m i j k x y) := by
  obtain ⟨_,hu,_,hv,l,r,sep⟩ := h
  obtain rfl := hu.unique g.block (g.left _) hx
  obtain rfl := hv.unique g.block (g.right _) hy
  let b := truth (Bit m.O i k)
  let c := truth (Bit m.O j k)
  have ex := revealed m i k
  have ey := revealed m j k
  have vx := hx.valid g.block (g.left _)
  have vy := hy.valid g.block (g.right _)
  have fx := flag_truth m (m.O.msp i (m.O.succ k))
  have fy := flag_truth m (m.O.msp j (m.O.succ k))
  obtain ⟨g₁,l'⟩ := p.one_ok hq vx (l _ fx) b
  obtain ⟨g₂,r'⟩ := p.one_ok g₁ vy ((r _ fy).stay _) c
  obtain ⟨g₃,sep'⟩ := p.compare_ok g₂ vx vy fx fy (truth_eq _) ex ey
    (l'.stay _) r' (fun h => ((sep h).stay _).stay _)
  unfold action run
  dsimp only
  rw [← assoc,← assoc]
  refine ⟨g₃,_,hx.advanceWord g.block (g.left _) (g.left _) fx ex,
    _,hy.advanceWord g.block (g.right _) (g.right _) fy ey,?_,?_,sep'⟩
  · intro z f
    have f' := fx.digit m.h b
    rw [← ex] at f'
    rw [f.unique f']
    exact (l'.stay _).stay _
  · intro t f
    have f' := fy.digit m.h c
    rw [← ey] at f'
    rw [f.unique f']
    exact r'.stay _

theorem step (v : m.R.Word) (h : p.rows m Z B R i j s v)
    (st : State W m Z B R i j s q) :
    State W m Z B R i j (m.O.succ s) (q ⋄ v) := by
  have progress : ∃ k, m.O.add s k=m.O.len (m.O.add i j) ∧
      Good (q ⋄ v) ∧ Seen W m Z B R (m.O.msp i k) (m.O.msp j k) (q ⋄ v) := by
    rcases h with ⟨rfl,rfl⟩|⟨ne,k,hk,ek,x,hx,y,hy,rfl⟩
    · refine ⟨_,m.h.discrete.zero_add _,?_⟩
      have ii := m.h.len_mono (le_add m.h i j)
      have jj := m.h.len_mono (le_add m.h j i)
      rw [m.h.discrete.add_comm j i] at jj
      rw [(msp_cut m.h).mpr ii,(msp_cut m.h).mpr jj]
      have ok := p.start st.1
      have first := m.stream.accept_member _ ok
      have f (z) (hz : Flag m.O m.O.zero z) :
          Has W (q ⋄ p.init m) (m.R.word (word initialBody)) z := by
        rw [hz.mp rfl]
        exact first
      exact ⟨ok.1,_,Raw.start g.block W,_,Raw.start g.block W,f,f,fun h => False.elim (h rfl)⟩
    · have le : m.O.le (m.O.succ k) (m.O.len (m.O.add i j)) := by
        rw [← ek,m.h.discrete.add_comm,Functional.Ops.succ]
        exact add_l m.h _ (m.h.discrete.one_le ne)
      have e : m.O.add s (m.O.succ k)=m.O.succ (m.O.len (m.O.add i j)) := by
        rw [← ek,Functional.Ops.succ,Functional.Ops.succ,m.h.discrete.add_assoc]
      exact ⟨k,ek,p.advance_seen g st.1 (st.2 _ le e) hx hy⟩
  obtain ⟨k,ek,hq,hk⟩ := progress
  refine ⟨hq,?_⟩
  intro l _ el
  rw [Functional.Ops.succ,Functional.Ops.succ,m.h.discrete.add_assoc,
    m.h.discrete.add_comm m.O.one,← m.h.discrete.add_assoc] at el
  have e := m.h.discrete.add_cancel el
  rw [m.h.discrete.add_comm] at e ek
  obtain rfl := m.h.discrete.add_cancel (e.trans ek.symm)
  exact hk

end Programs
end
end SIT.Sharp.Recast.Names

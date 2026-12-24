import Bridge.NameRead
import Bridge.ReplayWidth

/-! # Standard width and total capacity of all ordinary name-comparison rows -/
namespace SIT.Sharp.Recast.Names
variable [View]
open QNames FragModal Semantics Words FragDef
noncomputable section
variable {m : World} {W : List Nat} {Z B R i j k s l : m.D} {x y : m.R.Word}
    {a b : Nat}

def Fits (a : Nat) (l : m.D) (x : m.R.Word) :=
  m.O.le (m.h.size x) (m.R.mulFn (m.R.emb a) l)

omit [View] in
theorem Fits.mono (h : Fits a l x) (le : a ≤ b) : Fits b l x :=
  m.R.trans h (m.R.mul_le_mul_right _ ((m.R.le _ _).mpr le))

omit [View] in
theorem Fits.append (h : Fits a l x) (g : Fits b l y) : Fits (a+b) l (x ⋄ y) := by
  rw [Fits,size_cat,← m.R.add_emb,m.R.add_mul]
  exact m.R.add_le_add h g

omit [View] in
theorem Fits.empty (m : World) (a : Nat) (l : m.D) : Fits a l m.stream.empty := by
  rw [Fits,size_empty,m.h.emb_zero]
  exact m.h.discrete.least _

theorem Fits.block (ds : List F) {f : Bool → m.R.Word}
    (hl : m.O.le m.O.one l) (h : ∀ i, Fits a l (f i)) :
    Fits (Model.cost ds * (a+1)) l (Syntax.block f ds) := by
  obtain ⟨z,hz⟩ : ∃ z, ∀ i, m.O.le (f i).scale (f z).scale := by
    rcases m.h.discrete.total (f true).scale (f false).scale with e|e
    · exact ⟨false,fun i => by cases i; exact m.R.refl _; exact e⟩
    · exact ⟨true,fun i => by cases i; exact e; exact m.R.refl _⟩
  rw [Fits,← m.R.mul_emb,m.R.mul_assoc,m.h.mul_eq]
  apply m.R.trans (Padded.block_size _ hz ds)
  apply mul_l m.h
  rw [← m.R.add_emb,m.R.add_mul,m.R.one_mul]
  rw [m.h.add_eq]
  exact m.R.trans (add_r m.h (h z) m.O.one) (add_l m.h _ hl)

theorem Raw.fits (g : Budget.Block m.h (m.O.len Z) B R)
    (le : m.O.le (m.O.len i) B) (h : Raw W m Z B R i x)
    (small : m.O.le i s) : Fits (layout W).rate (m.O.succ (m.O.len s)) x := by
  have hx : (layout W).Prints m Z B R i (wrappedWord W x) := h
  exact m.R.trans ((size_le ..).mpr (FragWord.Word.right_le_cat_scale m.ind _ _))
    (m.R.trans (hx.1.bound g le) (m.R.mul_le_mul_left _
      (add_r m.h (m.h.len_mono small) m.O.one)))

namespace Programs
variable (p : Programs W)

def high (f : Bool → Nat) := max (f true) (f false)

omit [View] in
theorem below (f : Bool → Nat) (z : Bool) : f z ≤ high f := by
  cases z
  · exact Nat.le_max_right _ _
  · exact Nat.le_max_left _ _

def input (W : List Nat) := max (word initialBody).length (layout W).rate

def cost (p : Programs W) := max (Model.cost p.first)
  (max (high (fun z => high (fun b => Model.cost (p.digit z b))))
  (max (high (fun z => Model.cost (p.flags z)))
  (max (high (fun b => high (fun c => Model.cost (p.unequal b c))))
       (high (fun b => Model.cost (p.equal b))))))

def unit (p : Programs W) := p.cost * (input W + 1)
def rate (p : Programs W) := p.unit + (p.unit + p.unit)

theorem unit_fits {f : Bool → m.R.Word} {ds : List F} (c : Model.cost ds ≤ p.cost)
    (hl : m.O.le m.O.one l) (hf : ∀ i, Fits (input W) l (f i)) :
    Fits p.unit l (Syntax.block f ds) :=
  (Fits.block ds hl hf).mono (Nat.mul_le_mul_right _ c)

theorem init_fits (hl : m.O.le m.O.one l) : Fits p.rate l (p.init m) := by
  apply Fits.mono (a:=p.unit) _ (Nat.le_add_right _ _)
  apply p.unit_fits (Nat.le_max_left ..) hl
  intro _
  apply Fits.mono (a:=(word initialBody).length) _ (Nat.le_max_left ..)
  rw [Fits,size_word]
  have e := m.R.mul_le_mul_left (m.R.emb (word initialBody).length)
    (show m.O.le (m.R.emb 1) l by rwa [m.h.emb_one])
  rwa [m.R.mul_one] at e

theorem one_fits (hl : m.O.le m.O.one l) (hx : Fits (input W) l x) (z b : Bool) :
    Fits p.unit l (p.one z b x) := by
  unfold one
  split
  · exact Fits.empty .. 
  apply p.unit_fits _ hl (fun _ => hx)
  exact Nat.le_trans (below (fun b => Model.cost (p.digit z b)) b)
    (Nat.le_trans (below (fun z => high (fun b => Model.cost (p.digit z b))) z)
      (Nat.le_trans (Nat.le_max_left ..) (Nat.le_max_right ..)))

theorem args_fit (hx : Fits (input W) l x) (hy : Fits (input W) l y) (i : Bool) :
    Fits (input W) l (args x y i) := by
  cases i
  · exact hx
  · exact hy

theorem compare_fits (hl : m.O.le m.O.one l) (hx : Fits (input W) l x) (hy : Fits (input W) l y)
    (z t b c a : Bool) (hu : Fits (input W) l (advanceWord W z b x))
    (hv : Fits (input W) l (advanceWord W t c y)) :
    Fits p.unit l (p.compare z t b c a x y) := by
  unfold compare
  split
  · apply p.unit_fits _ hl (args_fit hu hv)
    exact Nat.le_trans (below (fun z => Model.cost (p.flags z)) _)
      (Nat.le_trans (Nat.le_max_left ..)
        (Nat.le_trans (Nat.le_max_right ..) (Nat.le_max_right ..)))
  split
  · apply p.unit_fits _ hl (args_fit hx hy)
    exact Nat.le_trans (below (fun c => Model.cost (p.unequal b c)) c)
      (Nat.le_trans (below (fun b => high (fun c => Model.cost (p.unequal b c))) b)
        (Nat.le_trans (Nat.le_max_left ..)
          (Nat.le_trans (Nat.le_max_right ..) (Nat.le_trans (Nat.le_max_right ..) (Nat.le_max_right ..)))))
  split
  · apply p.unit_fits _ hl (args_fit hx hy)
    exact Nat.le_trans (below (fun b => Model.cost (p.equal b)) b)
      (Nat.le_trans (Nat.le_max_right ..)
        (Nat.le_trans (Nat.le_max_right ..) (Nat.le_trans (Nat.le_max_right ..) (Nat.le_max_right ..))))
  · exact Fits.empty ..

theorem fits (g : Ready m Z B R i j) (h : p.rows m Z B R i j s x) :
    Fits p.rate (m.O.succ (m.O.len (m.O.add i j))) x := by
  have hl := m.h.discrete.one_le (m.h.discrete.succ_ne_zero (m.O.len (m.O.add i j)))
  rcases h with ⟨_,rfl⟩|⟨_,k,_,_,x,hx,y,hy,rfl⟩
  · exact p.init_fits hl
  have lx (k) : m.O.le (m.O.msp i k) (m.O.add i j) :=
    m.R.trans (msp_le m.h _ _) (le_add m.h _ _)
  have ly (k) : m.O.le (m.O.msp j k) (m.O.add i j) := by
    rw [m.h.discrete.add_comm]
    exact m.R.trans (msp_le m.h _ _) (le_add m.h _ _)
  have le : (layout W).rate ≤ input W := Nat.le_max_right ..
  have ax := (hx.fits g.block (g.left _) (lx _)).mono le
  have ay := (hy.fits g.block (g.right _) (ly _)).mono le
  have ux := hx.advanceWord g.block (g.left _) (g.left _) (flag_truth m _) (revealed m i k)
  have uy := hy.advanceWord g.block (g.right _) (g.right _) (flag_truth m _) (revealed m j k)
  have bx := (ux.fits g.block (g.left _) (lx _)).mono le
  have by' := (uy.fits g.block (g.right _) (ly _)).mono le
  exact (p.one_fits hl ax _ _).append ((p.one_fits hl ay _ _).append
    (p.compare_fits hl ax ay _ _ _ _ _ bx by'))

theorem plan (g : Ready m Z B R i j) : GridTape.Plan m (m.O.succ (m.O.len (m.O.add i j)))
    (m.O.mul (m.R.emb p.rate) (m.O.succ (m.O.len (m.O.add i j)))) (p.rows m Z B R i j) := by
  refine ⟨p.total g,fun _ => p.single g,fun _ h => ?_⟩
  rw [← m.h.mul_eq]
  exact p.fits g h

theorem State.begin {q : m.R.Word} (W : List Nat) (Z B R i j : m.D)
    (h : Recast.Good q) : State W m Z B R i j m.O.zero q := by
  refine ⟨h,?_⟩
  intro k hk e
  rw [m.h.discrete.zero_add] at e
  rw [e] at hk
  exact False.elim (m.h.discrete.succ_gt _ hk)

variable {Γ : Ctx m.D} (hz : Num m.O Γ (fun _ => Z)) (hb : Num m.O Γ (fun _ => B))
    (hr : Num m.O Γ (fun _ => R)) (hi : Num m.O Γ (fun _ => i)) (hj : Num m.O Γ (fun _ => j))
    (g : Ready m Z B R i j)
include hz hb hr hi hj g

theorem reader : GridTape.Reader m Γ (p.rows m Z B R i j) :=
  p.dynamic hz hb hr hi hj (fun _ => g)

theorem invariant (W : List Nat) : GridTape.Invariant m Γ (State W m Z B R i j) :=
  fun {_ _} e {_ _} hs hq =>
    state_def (hz.lift e) (hb.lift e) (hr.lift e) (hi.lift e) (hj.lift e) (fun _ => g) W hs hq

end Programs
end
end SIT.Sharp.Recast.Names

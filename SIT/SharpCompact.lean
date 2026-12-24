import SIT.SharpPrint
import SIT.SharpRank

/-!
# Stable compaction of a padded sequence

A completed count table determines the low-first output positions.
Both read directions and whole-interval preservation refer to that
same table and the ordinary sentinel word.
-/
namespace SIT.Sharp
open FragBuss FragDef Semantics

structure Compacted (m : World) (n : m.D) (keep : m.D → Prop)
    (tok count : m.D → m.D → Prop) (q : m.R.Word) : Prop where
  rank : Ranked m.O n keep count
  size : count n (m.h.size q)
  copy : ∀ i s d, m.R.LT i n → keep i → tok i d → m.R.LT d (m.R.emb 16) →
    count i s → Digit m q.raw s d
  source : ∀ s d, m.R.LT s (m.h.size q) → Digit m q.raw s d →
    ∃ i, m.R.LT i n ∧ keep i ∧ count i s ∧ tok i d

variable {m : World} {Γ : Ctx m.D} {σ : Val m.D} {x : Γ.X}
  {z n : Fn Γ} {P : Γ.X → m.D → Prop} {F C : Γ.X → m.D → m.D → Prop}

private def OutputDigit (m : World) (z n : m.D) (P : m.D → Prop)
    (F C : m.D → m.D → Prop) (s d : m.D) :=
  ∃ i, m.O.le i (m.O.len z) ∧ m.R.LT i n ∧ P i ∧ C i s ∧ F i d

private theorem OutputDigit.definable (hz : Num m.O Γ z) (hn : Num m.O Γ n)
    (hp : TestDef m.O Γ P) (hf : RuleDef m.O Γ F) (hc : RuleDef m.O Γ C) :
    RuleDef m.O Γ (fun y => OutputDigit m (z y) (n y) (P y) (F y) (C y)) := by
  intro Δ s e j d hj hd
  unfold OutputDigit
  apply (hz.lift e).sharpEx
  intro Θ r g i hi
  let h := e.comp g
  exact ((hn.lift h).leS hi).neg.and ((hp h hi).and
    ((hc h hi (hj.lift g)).and (hf h hi (hd.lift g))))

/-- Each retained cell has a unique ordinary digit. -/
def Digits (m : World) (n : m.D) (P : m.D → Prop) (F : m.D → m.D → Prop) :=
  ∀ i, m.R.LT i n → P i → ∃ d, m.R.LT d (m.R.emb 16) ∧ F i d ∧
    ∀ e, m.R.LT e (m.R.emb 16) → F i e → e = d

theorem compactWith (hx : Γ.sat σ x) (hz : Num m.O Γ z) (hn : Num m.O Γ n)
    (hp : TestDef m.O Γ P) (hf : RuleDef m.O Γ F) (hc : RuleDef m.O Γ C)
    (small : m.O.le (n x) (m.O.len (z x))) (law : PrefixLaw m.O (n x) (P x) (C x))
    (total : Digits m (n x) (P x) (F x)) :
    ∃ q, Compacted m (n x) (P x) (F x) (C x) q := by
  let h := m.h.discrete
  have rank := PrefixLaw.ranked m.h hx hz hn hc small law
  obtain ⟨t,nt⟩ := law.total _ (h.refl _)
  let G : Γ.X → m.D → m.D → Prop := fun y =>
    OutputDigit m (z y) (n y) (P y) (F y) (C y)
  have defG : RuleDef m.O Γ G :=
    OutputDigit.definable (m := m) hz hn hp hf hc
  obtain ⟨q,sz,out⟩ := printDigits (m := m) (Γ := Γ.push)
    (F := fun y => G y.1) (Ctx.assign hx t)
    (hz.lift Γ.ext) (Num.last m.O Γ) (defG.lift Γ.ext)
    (h.trans (law.bound (h.refl _) nt) small) (by
      rintro s d e _ bd ⟨i,_,li,pi,ic,fi⟩ be ⟨j,_,lj,pj,jc,fj⟩
      cases rank.same m.h li lj pi pj ic jc
      obtain ⟨u,_,_,un⟩ := total i li pi
      exact (un e be fj).trans (un d bd fi).symm)
  have copy (i s d : m.D) (li : m.R.LT i (n x)) (pi : P x i) (fi : F x i d)
      (bd : m.R.LT d (m.R.emb 16)) (ic : C x i s) : Digit m q.raw s d :=
    out s d (rank.below m.h li (h.refl _) pi ic nt) bd
      ⟨i,h.trans (m.R.le_of_lt li) small,li,pi,ic,fi⟩
  refine ⟨q,rank,sz.symm ▸ nt,copy,?_⟩
  intro s d lt read
  rw [sz] at lt
  obtain ⟨i,li,pi,ic⟩ := rank.inverse nt lt
  obtain ⟨e,be,fi,_⟩ := total i li pi
  rw [read.unique (copy i s e li pi fi be ic)]
  exact ⟨i,li,pi,ic,fi⟩

/-- Count the retained positions, then print their digits in order. -/
theorem compact (hx : Γ.sat σ x) (hz : Num m.O Γ z) (hn : Num m.O Γ n)
    (hp : TestDef m.O Γ P) (hf : RuleDef m.O Γ F)
    (small : m.O.le (n x) (m.O.len (z x))) (nz : m.O.len (z x) ≠ m.O.zero)
    (total : Digits m (n x) (P x) (F x)) :
    ∃ q : m.R.Word, ∃ b r t w,
      Compacted m (n x) (P x) (F x) (Blocks.Reader m.O (z x) b r t w (P x)) q := by
  obtain ⟨b,_,r,_,t,_,w,_,law⟩ := compressedCount (P := P) m.h hx hz hp small nz
  let V := Γ.push.push.push.push
  let e := Γ.push.push.push.ext
  let f := Γ.push.push.ext.comp e
  let g := Γ.push.ext.comp f
  let l := Γ.ext.comp g
  have hb := (Num.last m.O Γ).lift g
  have hr := (Num.last m.O Γ.push).lift f
  have ht := (Num.last m.O Γ.push.push).lift e
  have hw := Num.last m.O Γ.push.push.push
  have hx' := Ctx.assign (Ctx.assign (Ctx.assign (Ctx.assign hx b) r) t) w
  let K : V.X → m.D → Prop := fun y => P y.1.1.1.1
  let A : V.X → m.D → m.D → Prop := fun y =>
    Blocks.Reader m.O (z y.1.1.1.1) y.1.1.1.2 y.1.1.2 y.1.2 y.2 (K y)
  have hk : TestDef m.O V K := fun {_ _} r {_} => hp (l.comp r)
  have ha : RuleDef m.O V A := Blocks.Reader.defn (P := K) (hz.lift l) hb hr ht hw hk
  obtain ⟨q,done⟩ := compactWith (m := m) (Γ := V) (P := K) (C := A)
    (F := fun y => F y.1.1.1.1) hx' (hz.lift l) (hn.lift l) hk (hf.lift l) ha small law total
  exact ⟨q,b,r,t,w,done⟩

namespace Compacted
variable {n i s l : m.D} {keep : m.D → Prop} {tok count : m.D → m.D → Prop}
    {q v : m.R.Word} (c : Compacted m n keep tok count q)
include c

theorem length : m.O.le (m.h.size q) n := c.rank.bound (m.h.discrete.refl _) c.size

theorem smallCode : m.O.le (m.O.len q.code) (m.O.succ (offset m n)) := by
  change m.M.le (m.h.lenOps.len _) _
  rw [(size_jump q).code_len q,m.h.add_eq,m.h.emb_one]
  exact add_r m.h (m.R.mul_le_mul_right _ c.length) _

theorem interval (start : count i s) (last : m.O.le (m.O.add i l) n)
    (all : ∀ j, m.R.LT j l → keep (m.O.add i j)) :
    m.O.le (m.O.add s l) (m.h.size q) ∧
      (∀ j, m.O.le j l → count (m.O.add i j) (m.O.add s j)) ∧
      (∀ j d, m.R.LT j l → tok (m.O.add i j) d → m.R.LT d (m.R.emb 16) →
        Digit m q.raw (m.O.add s j) d) := by
  let h := m.h.discrete
  have span := c.rank.span start last all
  refine ⟨c.rank.mono last (h.refl _) (span l (h.refl _)) c.size,span,?_⟩
  intro j d lt rd bd
  have inside : m.R.LT (m.O.add i j) n := by
    apply succ_not_le m.h
    rw [Functional.Ops.succ,h.add_assoc]
    exact h.trans (add_l m.h i (h.discrete lt)) last
  exact c.copy _ _ _ inside (all _ lt) rd bd (span _ (m.R.le_of_lt lt))

/-- A contiguous block with no padding is literally the same ordinary
word at its ranked start. This includes its separators, if any. -/
theorem slice (start : count i s) (last : m.O.le (m.O.add i (m.h.size v)) n)
    (all : ∀ j, m.R.LT j (m.h.size v) → keep (m.O.add i j))
    (print : ∀ j d, m.R.LT j (m.h.size v) → Digit m v.raw j d → tok (m.O.add i j) d) :
    Slice q s v := by
  obtain ⟨bound,_,copy⟩ := c.interval start last all
  rw [← m.h.add_eq] at bound
  obtain ⟨w,read,sz⟩ := slice_exists (x := q) bound
  have eq : v = w := by
    apply digit_ext sz.symm
    intro j lt d rd
    apply (read.digits (sz.symm ▸ lt : m.R.LT j (m.h.size w))).mp
    rw [m.h.add_eq]
    exact copy j d lt (print j d lt rd) rd.small
  exact eq.symm ▸ read

end Compacted
end SIT.Sharp

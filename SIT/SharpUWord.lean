import SIT.SharpWord

/-! # Uniform bounded scans of ordinary words and proof lines at level zero -/
namespace SIT.Sharp
noncomputable section
abbrev join {m : World} (a b : m.R.Word) := m.stream.cat a b
scoped infixr:70 " ⋄ " => join
def Pref {m : World} (p x : m.R.Word) := ∃ u, x = p ⋄ u

namespace Uniform
open FragBuss Semantics FragCheck.Pattern
variable {Γ : Ctx} {p j t : Fn Γ}

theorem Num.jump (hj : Num Γ j) (hp : Num Γ p) :
    Pred Γ (fun m x => m.h.lenOps.Jump (j m x) (p m x)) := by
  have h := hp.bind (F := fun m x v => m.O.succ v = p m x ∧ m.O.len v = j m x)
    (fun {_ _} e {_} hv => (hv.succ.eq (hp.lift e)).and (hv.len.eq (hj.lift e)))
  refine (h.and (hp.len.eq hj.succ)).congr ?_
  intro m x
  rw [m.h.lenOps.jump_bounded]
  simp only [Ops.Models.add_eq,Ops.Models.emb_one,Ops.Models.len_eq]
  exact Iff.rfl

theorem Num.pow (hp : Num Γ p) :
    Pred Γ (fun m x => m.R.Pow (p m x)) := by
  refine (hp.len.bind (F := fun m x v => m.h.lenOps.Jump v (p m x))
    (fun {_ _} e {_} hv => hv.jump (hp.lift e))).congr ?_
  intro m x
  constructor
  · rintro ⟨_,_,hv⟩
    exact jump_pow m.h hv
  · intro a
    obtain ⟨v,hv⟩ := pow_jump m.h a
    refine ⟨v,?_,hv⟩
    change m.M.le v (m.h.lenOps.len (p m x))
    rw [hv.2]
    exact m.R.le_add_right _ _


theorem Num.radix (hp : Num Γ p) :
    Pred Γ (fun m x => m.R.Radix (p m x)) := by
  apply hp.pow.and
  refine (hp.bind (F := fun m x u =>
    p m x = m.R.addFn (m.R.emb 1) (m.R.mulFn (m.R.emb 15) u))
    (fun {_ _} e {_} hu => (hp.lift e).eq
      ((Num.emb _ 1).radd ((Num.emb _ 15).rmul hu)))).congr ?_
  intro m x
  constructor
  · exact fun ⟨u,_,h⟩ => ⟨u,h⟩
  · rintro ⟨u,hu⟩
    refine ⟨u,?_,hu⟩
    rw [hu]
    exact m.R.trans (m.R.le_mul_of_pos_left _ ((m.R.lt_emb 0 15).mpr (by decide)))
      (m.R.le_add_left _ _)

theorem Num.bit (ht : Num Γ t) (hj : Num Γ j) :
    Pred Γ (fun m x => Bit m.O (t m x) (j m x)) :=
  (ht.msp hj).eq ((ht.msp hj.succ).add (ht.msp hj.succ)).succ

variable {Γ : Ctx} {p q : WFn Γ} {n : Fn Γ}

theorem WNum.code (hp : WNum Γ p) : Num Γ (fun m x => (p m x).code) :=
  hp.raw.radd hp.scale

theorem WNum.size (hp : WNum Γ p) : Num Γ (fun m x => m.h.size (p m x)) :=
  hp.code.len.half.half

theorem WNum.eq (hp : WNum Γ p) (hq : WNum Γ q) :
    Pred Γ (fun m x => p m x = q m x) := by
  refine ((hp.scale.eq hq.scale).and (hp.raw.eq hq.raw)).congr ?_
  intro m x
  exact ⟨fun h => RingOps.Word.ext h.1 h.2,fun e => by rw [e]; exact ⟨rfl,rfl⟩⟩

theorem WNum.cat (hp : WNum Γ p) (hq : WNum Γ q) :
    WNum Γ (fun m x => p m x ⋄ q m x) :=
  ⟨hp.scale.rmul hq.scale,hp.raw.radd (hp.scale.rmul hq.raw)⟩

theorem WNum.empty (Γ : Ctx) : WNum Γ (fun m _ => m.stream.empty) :=
  ⟨Num.emb Γ 1,Num.emb Γ 0⟩

theorem WNum.sep (Γ : Ctx) : WNum Γ (fun m _ => m.stream.sep) :=
  ⟨Num.emb Γ 16,Num.emb Γ 13⟩

theorem WNum.word (Γ : Ctx) (ts : List Words.Tok) :
    WNum Γ (fun m _ => m.R.word ts) :=
  ⟨Num.emb Γ (Header.scale ts),Num.emb Γ (Header.raw ts)⟩

theorem WNum.oneDigit (hp : WNum Γ p) :
    Pred Γ (fun m x => (p m x).scale = m.R.emb 16) := hp.scale.eq (Num.emb Γ 16)

theorem WNum.isName (hp : WNum Γ p) :
    Pred Γ (fun m x => (p m x).isName) := (hp.raw.rmul (Num.emb Γ 16)).eq hp.scale

theorem WNum.digitName (hp : WNum Γ p) (hq : WNum Γ q) (b : Bool) :
    Pred Γ (fun m x => RingOps.Word.digitName b (p m x) (q m x)) := by
  have hn : Num Γ (fun m x => (p m x).nameFactor b) := by
    cases b
    · exact hp.raw
    · exact hp.scale
  exact hp.isName.and (hq.isName.and ((hp.raw.rmul hn).eq hq.raw))

section
variable {F : ∀ m : World, Γ.X m → m.R.Word → Prop}

theorem Num.exWord (hn : Num Γ n)
    (hf : ∀ {Δ : Ctx} {r : Proj Δ Γ}, Ext Δ Γ r → ∀ {w : WFn Δ},
      WNum Δ w → Pred Δ (fun m x => F m (r m x) (w m x))) :
    Pred Γ (fun m x => ∃ w, m.O.le w.scale (n m x) ∧ F m x w) := by
  let good (m : World) (s u : m.D) := m.R.Radix s ∧ m.R.LT u s
  let body (m : World) (x : Γ.X m) (s u : m.D) :=
    ∀ h : good m s u, F m x ⟨s,u,h.1,h.2⟩
  refine Pred.congr (P := fun m x => ∃ s, m.O.le s (n m x) ∧ ∃ u, m.O.le u s ∧
    good m s u ∧ body m x s u) ?_ ?_
  · apply hn.bind
    intro Δ r e s hs
    apply hs.bind
    intro Θ ρ f u hu
    have hk : Pred Θ (fun m x => good m (s m (ρ m x)) (u m x)) :=
      (hs.lift f).radix.and (hu.lt (hs.lift f))
    apply hk.guard
    let g := Θ.subExt (fun m x => good m (s m (ρ m x)) (u m x))
    let w : WFn (Θ.sub (fun m x => good m (s m (ρ m x)) (u m x))) :=
      fun m x => ⟨s m (ρ m x.val),u m x.val,x.property.1,x.property.2⟩
    have hw : WNum _ w := ⟨(hs.lift f).lift g,hu.lift g⟩
    exact (hf (e.comp (f.comp g)) hw).congr fun _ x => ⟨fun h _ => h,fun h => h x.property⟩
  intro m x
  constructor
  · rintro ⟨s,hs,u,_,g,h⟩
    exact ⟨⟨s,u,g.1,g.2⟩,hs,h g⟩
  · rintro ⟨w,hw,h⟩
    exact ⟨w.scale,hw,w.raw,m.R.le_of_lt w.small,⟨w.radix,w.small⟩,fun _ => h⟩

theorem Num.readWord (hn : Num Γ n)
    (hf : ∀ {Δ : Ctx} {r : Proj Δ Γ}, Ext Δ Γ r → ∀ {w : WFn Δ},
      WNum Δ w → Pred Δ (fun m x => F m (r m x) (w m x))) :
    Pred Γ (fun m x => ∃ w, w.code = n m x ∧ F m x w) := by
  refine (hn.exWord (F := fun m x w => w.code = n m x ∧ F m x w) ?_).congr ?_
  · intro Δ r e w hw
    exact (hw.code.eq (hn.lift e)).and (hf e hw)
  · intro m x
    exact ⟨fun ⟨w,_,h⟩ => ⟨w,h⟩,fun ⟨w,e,h⟩ => ⟨w,e ▸ w.scale_le_code,e,h⟩⟩

end
variable {F : ∀ m : World, Γ.X m → m.R.Word → m.R.Word → Prop}

theorem WNum.cut (hp : WNum Γ p)
    (hf : ∀ {Δ : Ctx} {r : Proj Δ Γ}, Ext Δ Γ r → ∀ {u v : WFn Δ},
      WNum Δ u → WNum Δ v → Pred Δ (fun m x => F m (r m x) (u m x) (v m x))) :
    Pred Γ (fun m x => ∃ u v, p m x = u ⋄ v ∧ F m x u v) := by
  refine Pred.congr (P := fun m x => ∃ u, m.O.le u.scale (p m x).scale ∧
    ∃ v, m.O.le v.scale (p m x).scale ∧ p m x = u ⋄ v ∧ F m x u v) ?_ ?_
  · apply hp.scale.exWord
    intro Δ r e u hu
    apply (hp.scale.lift e).exWord
    intro Θ s d v hv
    exact ((hp.lift (e.comp d)).eq ((hu.lift d).cat hv)).and (hf (e.comp d) (hu.lift d) hv)
  · intro m x
    constructor
    · rintro ⟨u,_,v,_,h⟩
      exact ⟨u,v,h⟩
    · rintro ⟨u,v,h,hf'⟩
      refine ⟨u,?_,v,?_,h,hf'⟩ <;> rw [h]
      · exact FragWord.Word.left_le_cat_scale m.ind u v
      · exact FragWord.Word.right_le_cat_scale m.ind u v

theorem WNum.eachCut (hp : WNum Γ p)
    (hf : ∀ {Δ : Ctx} {r : Proj Δ Γ}, Ext Δ Γ r → ∀ {u v : WFn Δ},
      WNum Δ u → WNum Δ v → Pred Δ (fun m x => F m (r m x) (u m x) (v m x))) :
    Pred Γ (fun m x => ∀ u v, p m x = u ⋄ v → F m x u v) :=
  (hp.cut (F := fun m x u v => ¬F m x u v)
    (fun {_ _} e {_ _} hu hv => (hf e hu hv).neg)).neg.congr (fun _ _ => by simp)

theorem WNum.subword (hp : WNum Γ p)
    {G : ∀ m : World, Γ.X m → m.R.Word → m.R.Word → m.R.Word → Prop}
    (hg : ∀ {Δ : Ctx} {r : Proj Δ Γ}, Ext Δ Γ r → ∀ {u a v : WFn Δ},
      WNum Δ u → WNum Δ a → WNum Δ v → Pred Δ (fun m x => G m (r m x) (u m x) (a m x) (v m x))) :
    Pred Γ (fun m x => ∃ u a v, p m x = (u ⋄ a) ⋄ v ∧ G m x u a v) := by
  refine (hp.cut (F := fun m x b v => ∃ u a, b = u ⋄ a ∧ G m x u a v) ?_).congr ?_
  · intro Δ r e b v hb hv
    apply hb.cut (F := fun m x u a => G m (r m x) u a (v m x))
    intro Θ s d u a hu ha
    exact hg (e.comp d) hu ha (hv.lift d)
  · intro m x
    constructor
    · rintro ⟨_,v,h,u,a,rfl,g⟩
      exact ⟨u,a,v,h,g⟩
    · rintro ⟨u,a,v,h,g⟩
      exact ⟨_,v,h,u,a,rfl,g⟩

theorem WNum.allPref (hp : WNum Γ p) {P : ∀ m : World, Γ.X m → m.R.Word → Prop}
    (hf : ∀ {Δ : Ctx} {r : Proj Δ Γ}, Ext Δ Γ r → ∀ {u : WFn Δ},
      WNum Δ u → Pred Δ (fun m x => P m (r m x) (u m x))) :
    Pred Γ (fun m x => ∀ u, Pref u (p m x) → P m x u) := by
  refine (hp.eachCut (F := fun m x u _ => P m x u)
    (by intro Δ r e u v hu _; exact hf e hu)).congr ?_
  intro m x
  exact ⟨fun h u ⟨v,e⟩ => h u v e,fun h u v e => h u ⟨v,e⟩⟩

variable {Γ : Ctx} {p q a : WFn Γ}

theorem WNum.push (hp : WNum Γ p) (ha : WNum Γ a) :
    WNum Γ (fun m x => m.stream.push (p m x) (a m x)) :=
  (hp.cat ha).cat (WNum.sep Γ)

theorem WNum.pref (hp : WNum Γ p) (hq : WNum Γ q) :
    Pred Γ (fun m x => ∃ z, q m x = m.stream.cat (p m x) z) := by
  refine (hq.cut (F := fun m x u _ => p m x = u) ?_).congr ?_
  · intro Δ r e u v hu _
    exact (hp.lift e).eq hu
  · intro m x
    constructor
    · rintro ⟨_,z,h,rfl⟩
      exact ⟨z,h⟩
    · rintro ⟨z,h⟩
      exact ⟨_,z,h,rfl⟩

theorem WNum.breakAt (hp : WNum Γ p) :
    Pred Γ (fun m x => m.stream.breakAt (p m x)) := by
  apply (hp.eq (WNum.empty Γ)).or
  refine (hp.cut (F := fun m _ _ v => m.stream.sep = v) ?_).congr ?_
  · intro Δ r _ u v _ hv
    exact (WNum.sep Δ).eq hv
  · intro m x
    constructor
    · rintro ⟨u,_,h,rfl⟩
      exact ⟨u,h⟩
    · rintro ⟨u,h⟩
      exact ⟨u,_,h,rfl⟩

theorem WNum.clean (ha : WNum Γ a) :
    Pred Γ (fun m x => m.stream.clean (a m x)) := by
  apply Pred.neg
  refine (ha.subword (G := fun m _ _ y _ => m.stream.sep = y) ?_).congr ?_
  · intro Δ r _ u y v _ hy _
    exact (WNum.sep Δ).eq hy
  · intro m x
    constructor
    · rintro ⟨u,_,v,h,rfl⟩
      exact ⟨u,v,h⟩
    · rintro ⟨u,v,h⟩
      exact ⟨u,_,v,h,rfl⟩

theorem WNum.segment (hp : WNum Γ p) (hq : WNum Γ q) (ha : WNum Γ a) :
    Pred Γ (fun m x => m.stream.segment (p m x) (q m x) (a m x)) :=
  hq.breakAt.and (ha.clean.and ((hq.push ha).pref hp))

theorem WNum.member (hp : WNum Γ p) (ha : WNum Γ a) :
    Pred Γ (fun m x => m.stream.member (p m x) (a m x)) := by
  refine (hp.cut (F := fun m x q _ => m.stream.segment (p m x) q (a m x)) ?_).congr ?_
  · intro Δ r e q v hq _
    exact (hp.lift e).segment hq (ha.lift e)
  · intro m x
    constructor
    · rintro ⟨q,_,_,h⟩
      exact ⟨q,h⟩
    · rintro ⟨q,h⟩
      obtain ⟨v,hv⟩ := h.2.2
      rw [m.stream.assoc,m.stream.assoc] at hv
      exact ⟨q,_,hv,h⟩

theorem WNum.eachSegment (hp : WNum Γ p)
    {F : ∀ m, Γ.X m → m.R.Word → m.R.Word → Prop}
    (hf : ∀ {Δ : Ctx} {r : Proj Δ Γ}, Ext Δ Γ r → ∀ {u a : WFn Δ},
      WNum Δ u → WNum Δ a → Pred Δ (fun m x => F m (r m x) (u m x) (a m x))) :
    Pred Γ (fun m x => ∀ u a, m.stream.segment (p m x) u a → F m x u a) := by
  refine (hp.subword (G := fun m x u a _ =>
    m.stream.segment (p m x) u a ∧ ¬F m x u a) ?_).neg.congr ?_
  · intro Δ r e u a v hu ha _
    exact ((hp.lift e).segment hu ha).and (hf e hu ha).neg
  · intro m x
    constructor
    · intro n u a g
      obtain ⟨v,hv⟩ := g.2.2
      rw [m.stream.assoc] at hv
      exact Classical.byContradiction (fun k => n ⟨u,a,_,hv,g,k⟩)
    · rintro h ⟨u,a,_,_,g,k⟩
      exact k (h u a g)

theorem WNum.factor (hp : WNum Γ p)
    {F : ∀ m, Γ.X m → m.R.Word → Prop}
    (hf : ∀ {Δ : Ctx} {r : Proj Δ Γ}, Ext Δ Γ r → ∀ {a : WFn Δ},
      WNum Δ a → Pred Δ (fun m x => F m (r m x) (a m x))) :
    Pred Γ (fun m x => ∃ a, Occurs m.stream a (p m x) ∧ F m x a) := by
  refine (hp.subword (G := fun m x _ a _ => F m x a)
    (fun {_ _} e {_ _ _} _ ha _ => hf e ha)).congr ?_
  intro m x
  constructor
  · rintro ⟨l,a,r,he,hf⟩
    exact ⟨a,⟨l,r,he.trans (m.stream.assoc _ _ _)⟩,hf⟩
  · rintro ⟨a,⟨l,r,he⟩,hf⟩
    exact ⟨l,a,r,he.trans (m.stream.assoc _ _ _).symm,hf⟩

end Uniform
end
end SIT.Sharp

import SIT.FragUBit
import SIT.FragScanInd
import SIT.FragWordName

/-!
# Uniform bounded syntax for the word model

Bound the scale by the input cap and the payload by the candidate scale.
After checking the radix and strict payload inequality this pair denotes
a genuine word. The formulas work simultaneously in all positive models,
including at nonstandard word codes.
-/
namespace SIT.FragU
open FragTable FragScan Semantics FragBuss
variable {Γ : Ctx} {p q : WFn Γ} {n : Fn Γ}

def Ctx.sub (Γ : Ctx) (P : Rel Γ) : Ctx where
  X m := Subtype (P m)
  next := Γ.next
  sat m σ x := Γ.sat m σ x.val
  stable := fun h => Γ.stable h

theorem Ctx.subExt (Γ : Ctx) (P : Rel Γ) : Ext (Γ.sub P) Γ (fun _ => Subtype.val) :=
  ⟨Nat.le_refl _,fun h => h⟩

theorem Pred.guard {P Q : Rel Γ} (hp : Pred Γ P)
    (hq : Pred (Γ.sub P) (fun m x => Q m x.val)) :
    Pred Γ (fun m x => P m x ∧ Q m x) := by
  obtain ⟨v,hv,dv⟩ := hq
  obtain ⟨u,hu,du⟩ := hp
  refine ⟨.neg (.imp u (.neg v)),by simp [Formula.bounded,hu,hv],?_⟩
  intro m σ x h
  by_cases p : P m x
  · have g := dv m σ ⟨x,p⟩ h
    change m.O.sat σ v ↔ Q m x at g
    simp [Ops.sat,du m σ x h,g,p]
  · simp [Ops.sat,du m σ x h,p]

/- Basic operations on a word supplied as two terms. -/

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
variable {F : ∀ m : Model, Γ.X m → m.R.Word → Prop}

theorem Num.exWord (hn : Num Γ n)
    (hf : ∀ {Δ : Ctx} {r : Proj Δ Γ}, Ext Δ Γ r → ∀ {w : WFn Δ},
      WNum Δ w → Pred Δ (fun m x => F m (r m x) (w m x))) :
    Pred Γ (fun m x => ∃ w, m.O.le w.scale (n m x) ∧ F m x w) := by
  let good (m : Model) (s u : m.D) := m.R.Radix s ∧ m.R.LT u s
  let body (m : Model) (x : Γ.X m) (s u : m.D) :=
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
variable {F : ∀ m : Model, Γ.X m → m.R.Word → m.R.Word → Prop}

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
    {G : ∀ m : Model, Γ.X m → m.R.Word → m.R.Word → m.R.Word → Prop}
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

theorem WNum.allPref (hp : WNum Γ p) {P : ∀ m : Model, Γ.X m → m.R.Word → Prop}
    (hf : ∀ {Δ : Ctx} {r : Proj Δ Γ}, Ext Δ Γ r → ∀ {u : WFn Δ},
      WNum Δ u → Pred Δ (fun m x => P m (r m x) (u m x))) :
    Pred Γ (fun m x => ∀ u, Pref u (p m x) → P m x u) := by
  refine (hp.eachCut (F := fun m x u _ => P m x u)
    (by intro Δ r e u v hu _; exact hf e hu)).congr ?_
  intro m x
  exact ⟨fun h u ⟨v,e⟩ => h u v e,fun h u v e => h u ⟨v,e⟩⟩

end SIT.FragU

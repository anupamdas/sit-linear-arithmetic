import SIT.FragCheckUMemory
import SIT.FragCheckRankStandard
import SIT.FragUWord
import SIT.FragUTyped

/-! # A single bounded formula for local operations on two-state trees -/

namespace SIT.FragU
open FragTable FragScan FragCheck
open Fold (parser W Values)
variable {Γ : Ctx} {w a : WFn Γ}

abbrev Engine := ∀ m : Model, Fold.Engine (parser m)
abbrev VFn (Γ : Ctx) := ∀ m, Γ.X m → Values m

def CanEval (Γ : Ctx) (v : VFn Γ) :=
  ∀ {Δ : Ctx} {r : Proj Δ Γ}, Ext Δ Γ r → ∀ {a u : WFn Δ},
    WNum Δ a → WNum Δ u → ∀ b, Pred Δ (fun m x => v m (r m x) b (a m x) (u m x))

def Operates (E : Engine) :=
  ∀ {Γ : Ctx} {a : WFn Γ} {v : VFn Γ}, WNum Γ a → CanEval Γ v → ∀ b,
    Pred Γ (fun m x => (E m).op (a m x) b (v m x))

theorem Operates.canRead {E : Engine} (he : Operates E) (hw : WNum Γ w) :
    CanRead Γ (fun m x => Fold.step (E m) (w m x)) := by
  intro Δ r e j p n hj hp hn b
  apply (hw.lift e).subword (G := fun m x _ a u =>
    (parser m).form a ∧ m.h.size (a ⋄ u) = j m x ∧
      (E m).op a b (fun c d s => Memory.read m (p m x) (n m x) c (m.h.size (d ⋄ s ⋄ u))))
  intro Θ s f l a u _ ha hu
  refine ha.form.and (((ha.cat hu).size.eq (hj.lift f)).and ?_)
  refine he ha (v := fun m x c d v =>
    Memory.read m (p m (s m x)) (n m (s m x)) c (m.h.size (d ⋄ v ⋄ u m x))) ?_ b
  intro Υ z g d v hd hv c
  have h := (hd.cat (hv.cat (hu.lift g))).size
  cases c
  · exact (hn.lift (f.comp g)).bit h
  · exact (hp.lift (f.comp g)).bit h

theorem Operates.root {E : Engine} (he : Operates E) (hw : WNum Γ w) (b : Bool) :
    Pred Γ (fun m x => Fold.root (E m) b (w m x)) :=
  at_def (F := fun m x => Fold.step (E m) (w m x)) (he.canRead hw)
    (hw.code.add hw.code).succ (hw.cat (WNum.empty Γ)).size b

abbrev Test := ∀ m : Model, W m → Prop
def Defines (f : Test) :=
  ∀ {Γ : Ctx} {a : WFn Γ}, WNum Γ a → Pred Γ (fun m x => f m (a m x))

private theorem constant (Γ : Ctx) (P : Prop) : Pred Γ (fun _ _ => P) := by
  have q := (Num.zero Γ).eq (Num.zero Γ)
  by_cases h : P
  · exact q.congr (fun _ _ => iff_of_true rfl h)
  · exact q.neg.congr (fun _ _ => iff_of_false (fun f => f rfl) h)

variable {lower : Test} {v : VFn Γ}

theorem univ_def (i : Nat) (hl : Defines lower) (ha : WNum Γ a)
    (hv : CanEval Γ v) (b : Bool) :
    Pred Γ (fun m x => Fold.univ i (lower m) b (v m x) (a m x)) := by
  have e : Ext Γ Γ (fun _ x => x) := ⟨Nat.le_refl _,fun h => h⟩
  cases b
  · exact (constant Γ (1 ≤ i)).and (hv e ha (WNum.empty Γ) false)
  · exact (constant Γ (2 ≤ i)).and (hl ha)

theorem rule_def (i : Nat) (hl : Defines lower) (ha : WNum Γ a)
    (hv : CanEval Γ v) (b : Bool) :
    Pred Γ (fun m x => Fold.rule (parser m) i (lower m) (a m x) b (v m x)) := by
  apply ha.cut (F := fun m x t u => One t ∧ Fold.body (parser m) i (lower m) t u b (v m x))
  intro Δ r e t u ht hu
  have tag (d : Words.Tok) := ht.eq (WNum.word Δ [d])
  refine (ht.scale.eq (Num.emb Δ 16)).and ?_
  unfold Fold.body
  refine ((tag .neg).imp (hu.form.and (hv e hu (WNum.empty _) (!b)))).and ?_
  refine ((tag .imp).imp ?_).and ?_
  · apply hu.cut
    intro Θ s f x y hx hy
    exact hx.form.and (hy.form.and
      ((hv (e.comp f) hx hy (!b)).and (hv (e.comp f) hy (WNum.empty _) b)))
  refine ((tag .iff).imp ?_).and ?_
  · apply hu.cut
    intro Θ s f x y hx hy
    exact hx.form.and (hy.form.and
      ((hv (e.comp f) hx hy false).and ((hv (e.comp f) hy (WNum.empty _) true).and
        ((hv (e.comp f) hy (WNum.empty _) false).and (hv (e.comp f) hx hy true)))))
  refine Pred.and ((tag .all).imp ?_) ((tag .bd).imp ?_)
  · apply hu.cut
    intro Θ s f x y hx hy
    exact hx.isName.and (hy.form.and
      (univ_def i hl hy (v := fun m z => v m (r m (s m z))) (fun g => hv ((e.comp f).comp g)) b))
  · apply hu.subword
    intro Θ s f x y a hx hy ha
    exact hx.isName.and (hy.isName.and (ha.form.and
      (univ_def i hl ha (v := fun m z => v m (r m (s m z))) (fun g => hv ((e.comp f).comp g)) b)))

end SIT.FragU

import SIT.SharpWordTests
import SIT.SharpPattern
import SIT.SharpNameIndex

/-! # Literal slots, constructor expressions, and unary-name comparisons -/
namespace SIT.Sharp.WordDef
open Semantics FragBuss FragDef
variable {m : World} {Γ : Ctx m.D} {p q : WFn m.h Γ}

theorem nameIndex (hp : WordDef m Γ p) {i : Fn Γ} (hi : Num m.O Γ i) :
    Pred m.O Γ (fun x => Names.Index m (p x) (i x)) :=
  (hp.isName.and (hp.size.eqS hi.succ)).congr fun _ => Names.Index.iff.symm

theorem digitName (hp : WordDef m Γ p) (hq : WordDef m Γ q) (b : Bool) :
    Pred m.O Γ (fun x => RingOps.Word.digitName b (p x) (q x)) := by
  obtain ⟨c,hc,le⟩ := hp.cap
  refine (hc.sharpEx (F := fun x i =>
    Names.Index m (p x) i ∧ Names.Index m (q x) (Names.twice m.O b i)) ?_).congr ?_
  · intro Δ r e i hi
    apply ((hp.lift e).nameIndex hi).and
    apply (hq.lift e).nameIndex
    cases b
    · exact hi.add hi
    · exact (hi.add hi).succ
  intro x
  constructor
  · rintro ⟨i,_,h,g⟩
    exact (h.digit_iff g).mpr rfl
  · intro d
    obtain ⟨i,h⟩ := Names.Index.exists_index (m := m) d.1
    exact ⟨_,m.R.trans h.bound (m.h.len_mono (le x)),h,h.digit d⟩

theorem expr {ρ : Γ.X → Nat → m.R.Word}
    (hρ : ∀ j, WordDef m Γ (fun x => ρ x j)) (e : ModelSchema.Expr) :
    WordDef m Γ (fun x => Matcher.expr m (ρ x) e) := by
  induction e with
  | arg j => exact hρ j
  | lit ts => exact word m Γ ts
  | tag d e ih => exact (word m Γ [d]).cat ih
  | cat e f he hf => exact he.cat hf

theorem matchExpr (hp : WordDef m Γ p) {ρ : Γ.X → Nat → m.R.Word}
    (hρ : ∀ j, WordDef m Γ (fun x => ρ x j)) (e : ModelSchema.Expr) :
    Pred m.O Γ (fun x => Matcher.expr m (ρ x) e = p x) :=
  (expr hρ e).eq hp

theorem base (hp : WordDef m Γ p) (b : List Fm) :
    Pred m.O Γ (fun x => ∃ A ∈ b, m.R.word (Words.word A) = p x) := by
  induction b with
  | nil => exact (hp.eq hp).neg.congr (fun _ => by simp)
  | cons a b ih =>
    refine (((word m Γ (Words.word a)).eq hp).or ih).congr ?_
    intro x
    simp

theorem atToken (hp : WordDef m Γ p) {i : Fn Γ} (hi : Num m.O Γ i) (t : Words.Tok) :
    Pred m.O Γ (fun x => Slice (p x) (i x) (m.R.word [t])) := by
  refine (hp.subword (G := fun x l u _ => m.h.size l = i x ∧ u = m.R.word [t]) ?_).congr ?_
  · intro Δ r e l u v hl hu _
    exact (hl.size.eqS (hi.lift e)).and (hu.eq (word m Δ [t]))
  intro x
  constructor
  · rintro ⟨u,_,v,eq,l,rfl⟩
    exact ⟨u,v,eq.trans (m.stream.assoc ..),l⟩
  · rintro ⟨u,v,eq,l⟩
    exact ⟨u,_,v,eq.trans (m.stream.assoc ..).symm,l,rfl⟩

end SIT.Sharp.WordDef

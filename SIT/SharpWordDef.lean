import SIT.SharpOutput

/-!
# Sharp evaluation of word expressions in one model

A definable word needs only a term for its token length, a term bounding
its code, and a sharp test for its bits. This covers arbitrary intervals
of words supplied as parameters, and expressions that concatenate them.
The word itself need never be quantified in an induction formula.
-/
namespace SIT.Sharp
open FragBuss Semantics FragDef Words FragCheck.Pattern
variable {m : World} {Γ Δ : Ctx m.D} {r : Δ.X → Γ.X}

structure WordDef (m : World) (Γ : Ctx m.D) (w : WFn m.h Γ) : Prop where
  size : Num m.O Γ (fun x => m.h.size (w x))
  cap : ∃ c, Num m.O Γ c ∧ ∀ x, m.O.le (w x).code (c x)
  bit : ∀ {Δ : Ctx m.D} {r : Δ.X → Γ.X}, Ext Δ Γ r → ∀ {i : Fn Δ},
    Num m.O Δ i → Pred m.O Δ (fun x => Bit m.O (w (r x)).raw (i x))

namespace WordDef
variable {w u v : WFn m.h Γ} {a n i : Fn Γ}

theorem lift (hw : WordDef m Γ w) (e : Ext Δ Γ r) : WordDef m Δ (fun x => w (r x)) := by
  obtain ⟨c,hc,h⟩ := hw.cap
  exact ⟨hw.size.lift e,⟨_,hc.lift e,fun _ => h _⟩,fun {_ _} f => hw.bit (e.comp f)⟩

theorem ofNum (hw : WNum m.h Γ w) : WordDef m Γ w :=
  ⟨hw.size,⟨_,hw.code,fun _ => m.h.discrete.refl _⟩,
    fun {_ _} e {_} hi => Bit.definable (hw.raw.lift e) hi⟩

theorem word (m : World) (Γ : Ctx m.D) (ts : List Tok) :
    WordDef m Γ (fun _ => m.R.word ts) :=
  ofNum ⟨Num.emb m.h Γ (Header.scale ts),Num.emb m.h Γ (Header.raw ts)⟩

theorem empty (m : World) (Γ : Ctx m.D) :
    WordDef m Γ (fun _ => m.stream.empty) := word m Γ []

theorem sep (m : World) (Γ : Ctx m.D) :
    WordDef m Γ (fun _ => m.stream.sep) := word m Γ [.sep]

theorem here (hw : WordDef m Γ w) (hi : Num m.O Γ i) :
    Pred m.O Γ (fun x => Bit m.O (w x).raw (i x)) :=
  hw.bit (r := id) ⟨Nat.le_refl _,fun h => h⟩ hi

theorem width (hw : WordDef m Γ w) :
    Num m.O Γ (fun x => offset m (m.h.size (w x))) :=
  Num.rmul m.h hw.size (Num.emb m.h Γ 4)


theorem raw_lt {u : m.R.Word} {i : m.D} (h : Bit m.O u.raw i) :
    m.R.LT i (offset m (m.h.size u)) :=
  m.R.lt_of_lt_of_le (bit_lt m.h h) (((size_jump u).boundary _).mp u.small)

theorem raw_cap {u : m.R.Word} {i c : m.D} (h : Bit m.O u.raw i) (le : m.O.le u.code c) :
    m.O.le i (m.O.len c) :=
  m.R.trans (m.R.le_of_lt (bit_lt m.h h)) (m.h.len_mono
    (m.R.trans (m.R.le_add_right u.raw u.scale) le))

theorem cat (hu : WordDef m Γ u) (hv : WordDef m Γ v) :
    WordDef m Γ (fun x => u x ⋄ v x) := by
  obtain ⟨b,hb,ub⟩ := hu.cap
  obtain ⟨c,hc,vc⟩ := hv.cap
  refine ⟨(Num.radd m.h hu.size hv.size).congr (fun _ => (size_cat ..).symm),
    ⟨_,Num.rmul m.h hb hc,fun x => m.R.trans (FragWord.Word.cat_code_le m.ind _ _)
      (m.R.mul_le_mul (ub x) (vc x))⟩,?_⟩
  intro Δ r e i hi
  have right : Pred m.O Δ (fun x => ∃ j, m.O.le j (m.O.len (c (r x))) ∧
      m.R.addFn (offset m (m.h.size (u (r x)))) j = i x ∧ Bit m.O (v (r x)).raw j) := by
    apply (hc.lift e).sharpEx
    intro Θ s f j hj
    exact ((Num.radd m.h (hu.width.lift (e.comp f)) hj).eqS (hi.lift f)).and (hv.bit (e.comp f) hj)
  refine ((hu.bit e hi).or right).congr ?_
  intro x
  rw [← raw_join,bit_append m.h (size_jump _) (u (r x)).small]
  apply or_congr Iff.rfl
  constructor
  · rintro ⟨j,_,h,t⟩
    exact ⟨j,(m.R.add_comm ..).trans h,t⟩
  · rintro ⟨j,h,t⟩
    exact ⟨j,raw_cap t (vc _),(m.R.add_comm ..).trans h,t⟩

theorem eq (hu : WordDef m Γ u) (hv : WordDef m Γ v) :
    Pred m.O Γ (fun x => u x = v x) := by
  obtain ⟨c,hc,b⟩ := hu.cap
  have eqv := hc.sharpAll (F := fun x i =>
      Bit m.O (u x).raw i ↔ Bit m.O (v x).raw i)
    (fun {_ _} e {_} hi => (hu.bit e hi).iff (hv.bit e hi))
  refine ((hu.size.eqS hv.size).and eqv).congr ?_
  intro x
  constructor
  · rintro ⟨le,h⟩
    apply word_ext le
    intro i hi
    apply h i
    apply m.R.trans _ (m.h.len_mono (b x))
    change m.M.le _ (m.h.lenOps.len _)
    rw [(size_jump _).code_len]
    exact m.R.trans (m.R.le_of_lt hi) (m.R.le_add_right ..)
  · intro h
    dsimp only
    rw [h]
    exact ⟨rfl,fun _ _ => Iff.rfl⟩

theorem extract (hw : WordDef m Γ w) (ha : Num m.O Γ a) (hn : Num m.O Γ n)
    (h : ∀ x, Slice (w x) (a x) (u x) ∧ m.h.size (u x) = n x) : WordDef m Γ u := by
  obtain ⟨c,hc,b⟩ := hw.cap
  have len : Num m.O Γ (fun x => m.h.size (u x)) := hn.congr (fun x => (h x).2.symm)
  refine ⟨len,⟨_,hc,?_⟩,?_⟩
  · intro x
    apply m.R.trans _ (b x)
    obtain ⟨p,q,e,_⟩ := (h x).1
    rw [e]
    exact m.R.trans (FragWord.Word.left_le_cat_code m.ind _ _)
      (FragWord.Word.right_le_cat_code m.ind _ _)
  intro Δ r e i hi
  let four := Num.emb m.h Δ 4
  have off := Num.radd m.h (Num.rmul m.h (ha.lift e) four) hi
  refine (((Num.rmul m.h (len.lift e) four).leS hi).neg.and (hw.bit e off)).congr ?_
  intro x
  exact ⟨fun g => ((h _).1.bits g.1).mp g.2,fun b =>
    ⟨raw_lt b,((h _).1.bits (raw_lt b)).mpr b⟩⟩

end WordDef
end SIT.Sharp

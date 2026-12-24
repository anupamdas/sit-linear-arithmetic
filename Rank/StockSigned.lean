import Rank.StockRead

/-! The finite catalog is a signed query on the two packed tapes. -/
namespace Rank.Gap.Check

open SIT SIT.FragBuss SIT.FragDef SIT.Semantics SIT.Words Blocks.Parser Blocks.Plain Rank.Engine Rank.Warp
open scoped SIT.Sharp
open SIT.Sharp.Recast
noncomputable section
variable {m : Engine} {Γ : Frame} {s : m.X}

open Rank.Print Form

variable {n w z q s' b t f g : Expression Γ}


def lowPower (t j : m.X) := maxLow t j + 1

theorem Value.lowPower (a : Value Γ t) (u : Value Γ f) :
    Value Γ (fun m x => Check.lowPower (t m x) (f m x)) :=
  (a.maxLow u).add (Range.one Γ).toValue

theorem Value.depthOf (a : Value Γ f) :
    Value Γ (fun m x => Check.depthOf (f m x)) :=
  a.len.toValue.len.toValue.len.toValue.add (Range.number Γ 2).toValue

theorem Range.eight (a : Range Γ f) :
    Range Γ (fun m x => 8*f m x) :=
  (Range.number Γ 6).mul a

theorem initialSigned (a : Range Γ n) (r : Value Γ w) (c : Value Γ z) (v : Range Γ b)
    (u : Range Γ s') (e : Value Γ f) (p : Value Γ t) :
    Signed Γ (fun m x =>
      let H := onShelf (n m x) (w m x) (z m x)
      let k := depthOf (s' m x)
      let s := s' m x
      (∀ y, y ≤ b m x → H 0 y) ∧
      (∀ i j, i ≤ 8*s → j ≤ 8*s → H k (field (f m x) i j)) ∧
      (∀ i, i<s*s → H k (lowPower (t m x) i)) ∧
      ∀ y, y ≤ s → H k y) := by
  let l := u.toValue.depthOf
  let a' := a.pull .index
  let r' := r.pull .index
  let c' := c.pull .index
  let i := (Range.last (Γ := Γ)).toValue
  apply Signed.and
  · apply v.allSigned
    exact onSigned a' r' c' zeroValue i
  apply Signed.and
  · apply doubleEvery u.eight
    intro Δ j y f g a1 b1
    exact onSigned (a.atSlots y) (r.atSlots y) (c.atSlots y) (l.atSlots y)
      ((e.atSlots y).field a1 b1)
  apply Signed.and
  · let h := u.mul u
    apply Signed.congr (h.allSigned (U := fun m x i =>
      i < s' m x*s' m x → onShelf (n m x) (w m x) (z m x)
      (depthOf (s' m x)) (lowPower (t m x) i))
      ((i.lt (h.toValue.pull .index)).imp
        (onSigned a' r' c' (l.pull .index) ((p.pull .index).lowPower i))))
    exact fun _ _ => ⟨fun y j k => y j k.le k,fun y j _ => y j⟩
  apply u.allSigned
  exact onSigned a' r' c' (l.pull .index) i

theorem closingSigned (a : Range Γ n) (r : Value Γ w) (c : Value Γ z) (u : Value Γ s') :
    Signed Γ (fun m x =>
      let H := onShelf (n m x) (w m x) (z m x)
      (∀ l y, H (l+1) y → H l y) ∧
      ∀ l y v, H (l+1) y → H (l+1) v → m.R.len (concatenate y v) ≤ s' m x →
        H l (concatenate y v)) := by
  apply Signed.and
  · apply aboveEvery a r c
    intro Δ j b l y h f
    exact onSigned (a.atSlots b) (r.atSlots b) (c.atSlots b) h f
  apply Signed.congr (aboveEvery (U := fun m x l y =>
    ∀ v, onShelf (n m x) (w m x) (z m x) (l+1) v →
      m.R.len (concatenate y v) ≤ s' m x →
      onShelf (n m x) (w m x) (z m x) l (concatenate y v)) a r c ?_)
  · exact fun _ _ => ⟨fun h l y v z => h l y z v,fun h l y z v => h l y v z⟩
  intro Δ j b l y h f
  apply rowEvery (a.atSlots b) (r.atSlots b) (c.atSlots b) (h.add (Range.one Δ).toValue)
  intro Ξ k d g i
  let o := (f.atSlots d).concatenate i
  let v := b.comp d
  exact (o.len.toValue.le (u.atSlots v)).imp
    (onSigned (a.atSlots v) (r.atSlots v) (c.atSlots v) (h.atSlots d) o)

theorem sliceSigned (a : Range Γ n) (r : Value Γ w) (c : Value Γ z) (d : Value Γ q)
    (u : Range Γ s') (p : Value Γ t) :
    Signed Γ (fun m x => ∀ y, onShelf (n m x) (w m x) (z m x) 0 y →
      has (n m x) (w m x) (q m x) 0 y ∧
      ∀ i j, i ≤ s' m x → j ≤ s' m x →
        has (n m x) (w m x) (q m x) 0 (field y i j + lowPower (t m x) j)) := by
  apply rowEvery a r c zeroValue
  intro Δ j b g y
  apply (hasSigned (a.atSlots b) (r.atSlots b) (d.atSlots b) 0 y).and
  apply doubleEvery (u.atSlots b)
  intro Ξ k l f1 f2 i j
  let v := b.comp l
  exact hasSigned (a.atSlots v) (r.atSlots v) (d.atSlots v) 0
    (((y.atSlots l).field i j).add ((p.atSlots v).lowPower j))

theorem contentsSigned (a : Range Γ n) (r : Value Γ w) (c : Value Γ z) (d : Value Γ q)
    (u : Range Γ s') (e : Value Γ f) (v : Range Γ b) (p : Value Γ t) :
    Signed Γ (fun m x => contents (n m x) (w m x) (z m x) (q m x) (s' m x)
      (f m x) (b m x) (lowPower (t m x))) := by
  apply (((initialSigned a r c v u e p).and (closingSigned a r c (u.mul u).toValue)).and
    (sliceSigned a r c d (u.mul u) p)).congr
  intro m x
  exact ⟨fun ⟨⟨⟨w,e,s,v⟩,h,o⟩,p⟩ => ⟨w,e,s,v,h,o,p⟩,fun ⟨w,e,s,v,h,o,p⟩ =>
    ⟨⟨⟨w,e,s,v⟩,h,o⟩,p⟩⟩

end
end Rank.Gap.Check

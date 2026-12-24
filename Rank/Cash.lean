import Rank.CountBars

/-!
# Charging the lengths and individual line positions of proof fragments
-/

namespace Rank.Warp

open SIT SIT.FragBuss SIT.FragDef SIT.Semantics SIT.Words Blocks.Parser Blocks.Plain Rank.Engine Rank.Print
open scoped SIT.Sharp
noncomputable section
variable {m : Engine} [Engine.Wide m] {w v a b c d u x y z p q t : T m} {i j k l n e s : m.X} {A B : Fm} {δ : Tok} {D : Job m}


abbrev snoc (v x : T m) := (v ⋄ x) ⋄ tok m .sep
abbrev line (x : T m) := x ⋄ tok m .sep

theorem snoc_len (v x : T m) : size (snoc v x) = size v + size x + 1 := by
  rw [snoc,cat,st,cat]

theorem member_size (g : has v x) : size x ≤ size v := by
  obtain ⟨r,_,_,z,e⟩ := g
  change v = snoc r x ⋄ z at e
  rw [e,cat,snoc_len]
  counting [nn (size r),nn (size z)]

theorem parts (e : (S0 m).breakAt v) (a : has (v ⋄ w) x) :
    has v x ∨ has w x := by
  obtain ⟨r,t⟩ := a
  rcases (S0 m).segment_split e t with b|⟨q,_,b⟩
  · exact .inl ⟨r,b⟩
  exact .inr ⟨q,b⟩

theorem join_holds (h : holds v) (g : holds w) : holds (v ⋄ w) :=
  (S0 m).good_cat ((S0 m).ok_mono (lab m)) h g

theorem snoc_iff (a : (S0 m).breakAt v) (f : legal x) :
    has (snoc v x) y ↔ has v y ∨ y=x :=
  (S0 m).member_snoc_iff a f

namespace Job

def LinesNear (D : Job m) (c : m.X) (v : T m) :=
  ∀ x, has v x → Band D.r c x

def Funded (D : Job m) (v : T m) :=
  D.Modest (D.fee v) ∧ ∃ k : ℕ, D.LinesNear (k:m.X) v

theorem LinesNear.mono (h : D.LinesNear i v) (e : i ≤ j) : D.LinesNear j v :=
  fun _ t => (h _ t).weaken e

theorem LinesNear.append (h : D.LinesNear i v) (g : D.LinesNear i w) (e : (S0 m).breakAt v) :
    D.LinesNear i (v ⋄ w) :=
  fun x l => (parts e l).elim (h x) (g x)

theorem LinesNear.extend (h : D.LinesNear i v) (g : Band D.r i x)
    (b : (S0 m).breakAt v) (a : legal x) : D.LinesNear i (snoc v x) := by
  intro y t
  rcases (snoc_iff b a).mp t with e|rfl
  · exact h _ e
  exact g

theorem Funded.append (h : D.Funded v) (g : D.Funded w) (e : (S0 m).breakAt v) :
    D.Funded (v ⋄ w) := by
  obtain ⟨k,x⟩ := h.2
  obtain ⟨l,y⟩ := g.2
  refine ⟨by rw [D.fee_cat]; exact h.1.plus g.1,k+l,?_⟩
  rw [Nat.cast_add]
  exact (x.mono le_self_add).append (y.mono le_add_self) e

theorem Funded.snoc (h : D.Funded v) (g : D.Cheap x) (b : (S0 m).breakAt v) (a : legal x) :
    D.Funded (Warp.snoc v x) := by
  obtain ⟨k,t⟩ := h.2
  obtain ⟨l,y⟩ := g.2
  refine ⟨?_,k+l,?_⟩
  · rw [Warp.snoc,D.fee_snoc _ a]
    exact ((h.1.plus g.1).plus (D.modest_page.weaken D.p.one.le)).plus D.modest_page
  rw [Nat.cast_add]
  exact (t.mono le_self_add).extend (y.weaken le_add_self) b a

theorem Funded.empty (D : Job m) : D.Funded (nil m) :=
  ⟨D.modest_page.weaken (D.fee_nil.le.trans (nn _)),0,fun _ ⟨_,s⟩ => ((S0 m).no_segment_empty s).elim⟩

theorem Funded.single (g : D.Cheap x) (a : legal x) : D.Funded (line x) := by
  have t := (Funded.empty D).snoc g (.inl rfl) a
  unfold Warp.snoc at t
  rw [nil,Print.empty,Sharp.leftId] at t
  exact t

theorem Funded.member (h : D.Funded v) (g : has v x) : D.Cheap x :=
  ⟨h.1.weaken ((member_size g).trans (D.fee_le v)),let ⟨k,q⟩ := h.2; ⟨k,q _ g⟩⟩

end Job

end
end Rank.Warp


import Rank.Propagate

/-!
# A nonrecursive view of sorted internal words
-/

namespace Rank.Print

open SIT SIT.FragBuss SIT.FragDef SIT.Semantics SIT.Words Blocks.Parser Blocks.Plain Rank.Engine
open scoped SIT.Sharp
noncomputable section
variable {m : Engine} {h : m.Upper} {w v x y z a b p : Text h} {i j k d n : m.X} {s u t : m.Pos} {r : m.Page} {c : Channel} {U : Theory} {d : Tok} {R : Rating h U}


open Sharp.Grammar

inductive View {m : Engine} {h : m.Upper} : Text h → Prop where
  | atom {x : Text h} : Atomic x → View x
  | neg {x : Text h} : Formed x → View (tag h .neg ⋄ x)
  | binary {x y : Text h} {d : Tok} : d = .imp ∨ d = .iff → Formed x → Formed y →
      View (tag h d ⋄ x ⋄ y)
  | quantifier {x y : Text h} : x.isName → Formed y → View (tag h .all ⋄ x ⋄ y)
  | bounded {x y z : Text h} : x.isName → y.isName → Formed z →
      View (tag h .bd ⋄ x ⋄ y ⋄ z)

theorem view (f : Formed x) : View x := by
  obtain ⟨d,t,u,rfl,a⟩ := f.out
  simp only [formTags,List.mem_cons,List.not_mem_nil,or_false] at t
  rcases t with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [slots,Args,if_false,if_true,Bool.false_eq_true] at a
  · obtain ⟨x,_,rfl,x',y,_,rfl,y',rfl⟩ := a
    rw [Sharp.rightId]
    exact .atom (.two (by decide) x' y')
  · obtain ⟨x,_,rfl,x',rfl⟩ := a
    rw [Sharp.rightId]
    exact .atom (.zero x')
  · obtain ⟨x,_,rfl,x',y,_,rfl,y',rfl⟩ := a
    rw [Sharp.rightId]
    exact .atom (.two (by decide) x' y')
  · obtain ⟨x,_,rfl,x',y,_,rfl,y',z,_,rfl,z',rfl⟩ := a
    rw [Sharp.rightId]
    exact .atom (.three (by decide) x' y' z')
  · obtain ⟨x,_,rfl,x',y,_,rfl,y',z,_,rfl,z',rfl⟩ := a
    rw [Sharp.rightId]
    exact .atom (.three (by decide) x' y' z')
  · obtain ⟨x,_,rfl,x',y,_,rfl,y',rfl⟩ := a
    rw [Sharp.rightId]
    exact .atom (.two (by decide) x' y')
  · obtain ⟨x,_,rfl,x',y,_,rfl,y',rfl⟩ := a
    rw [Sharp.rightId]
    exact .binary (.inl rfl) x' y'
  · obtain ⟨x,_,rfl,x',rfl⟩ := a
    rw [Sharp.rightId]
    exact .neg x'
  · obtain ⟨x,_,rfl,x',y,_,rfl,y',rfl⟩ := a
    rw [Sharp.rightId]
    exact .binary (.inr rfl) x' y'
  · obtain ⟨x,_,rfl,x',y,_,rfl,y',rfl⟩ := a
    rw [Sharp.rightId]
    exact .quantifier x' y'
  · obtain ⟨x,_,rfl,x',y,_,rfl,y',z,_,rfl,z',rfl⟩ := a
    rw [Sharp.rightId]
    exact .bounded x' y' z'


end
end Rank.Print


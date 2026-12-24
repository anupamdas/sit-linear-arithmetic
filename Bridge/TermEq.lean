import Bridge.DataRead
import Bridge.BinaryPrint

/-! # Literal constructor identities for caches and generalization -/
namespace SIT.Sharp.Recast.Build.Data
variable [View]
open Grammar FragLengthGraph Chronological Words
noncomputable section

variable {m : World} {p a b x y t : m.R.Word} {W : List Nat}
  {d : Nat} {r : Tok} {l k : Bool} (u : Data p d W)

theorem marked_eq (h : Mark.marked lengthF p d a)
    (n : node (Node.layout W) u.name u.get a b) : u.term a = b := by
  have g : Functional u.name := Recast.Names.Graph.functional u.names W
  exact body_unique (L := Node.layout W) (N := u.name) (T := u.get) (Mark.marked lengthF p d)
    g u.single (u.term_equation (Or.inl h)) (Or.inl ⟨h,n⟩)

theorem term_two (tag : r ∈ formTags) (e : slots r = [l,k])
    (h : Mark.marked lengthF p d (m.R.word [r] ⋄ a ⋄ b))
    (f : input u.name u.get l a x) (g : input u.name u.get k b y) :
    u.term (m.R.word [r] ⋄ a ⋄ b) = Binary.combine W r x y := by
  let L := Node.layout W
  let v := m.R.word (L.pre r 1) ⋄ x ⋄ m.R.word (L.pre r 0) ⋄ y
  apply u.marked_eq h
  refine ⟨r,tag,a ⋄ b,v,rfl,rfl,?_⟩
  rw [e]
  refine ⟨a,b,rfl,x,m.R.word (L.pre r 0) ⋄ y,rfl,f,b,m.stream.empty,
    (rightId b).symm,y,m.stream.empty,?_,g,rfl,rfl⟩
  rw [rightId]
  rfl

theorem term_imp (ha : tallies.form m a) (hb : tallies.form m b)
    (h : m.stream.member p (arrow a b)) :
    u.term (arrow a b) = Binary.combine W .imp (u.term a) (u.term b) := by
  have f : Mark.marked lengthF p d (arrow a b) := Or.inl (Mark.root d h)
  exact u.term_two (r:=.imp) (l:=true) (k:=true) (by decide) rfl f
    ⟨ha,u.term_get (Or.inr ⟨_,f,false,Mark.imp_child ha hb false⟩)⟩
    ⟨hb,u.term_get (Or.inr ⟨_,f,true,Mark.imp_child ha hb true⟩)⟩

theorem term_all (hx : x.isName) (hb : tallies.form m b)
    (h : m.stream.member p (m.R.word [.all] ⋄ x ⋄ b)) (v : u.name x t) :
    u.term (m.R.word [.all] ⋄ x ⋄ b) = Binary.combine W .all t (u.term b) := by
  have f : Mark.marked lengthF p d (m.R.word [.all] ⋄ x ⋄ b) := Or.inl (Mark.root d h)
  exact u.term_two (r:=.all) (l:=false) (k:=true) (by decide) rfl f
    ⟨hx,v⟩ ⟨hb,u.term_get (Or.inr ⟨_,f,false,Mark.all_child hx hb⟩)⟩

end
end SIT.Sharp.Recast.Build.Data

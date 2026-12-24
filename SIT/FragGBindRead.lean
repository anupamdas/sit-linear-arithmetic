import SIT.FragGBindKind
import SIT.FragGBindInputs
import SIT.FragCheckBinaryItems

/-! # Reading the two marked constructors above an instruction guard -/
namespace SIT.FragNode.GBind
open Words FragLengthGraph FragScan FragPresentation FragCheck
open FragMatrixScan FragNode.Pass
open FragScan.Grammar (tallies)
open FragTable (Model)
noncomputable section

variable {m : Model} {x b p z t q : m.R.Word} {n : m.D} {i d : Nat} {W : List Nat}

def pair (W : List Nat) (d : Tok) (u v : m.R.Word) :=
  m.R.word ((layout W).header d) ⋄ m.R.word ((layout W).pre d 1) ⋄ u ⋄
    m.R.word ((layout W).pre d 0) ⋄ v

theorem needed_out (hx : x.isName) (fb : tallies.form m b)
    (r : Request) (hr : r ∈ requests i) (hg : guarded r)
    (h : needed i (m.R.word [.all] ⋄ x ⋄ b) r) :
    rankReq i r ∈ requests i ∧
    (∀ s ∈ extras r, s ∈ requests i ∧ needed i b s) ∧
    ∃ g a, b = m.R.word [.imp] ⋄ g ⋄ a ∧ tallies.form m g ∧
      Guard lengthF x g ∧ tallies.form m a ∧ needed i a (rankReq i r) := by
  cases r with
  | matrix =>
    refine ⟨FragPositive.Binary.sign_request.mpr (Nat.le_refl i),?_,
      (Guarded.all (tallies.form_all hx fb) hx lengthF i true).mp h.2.2.2⟩
    intro s hs
    simp only [extras,List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl|rfl
    · exact ⟨by simp [requests],((WellBounds.cat_iff (Closed.name hx)).mp
        ((WellBounds.tag (by decide : Tok.all ≠ .bd)).mp h.2.1)).2⟩
    · exact ⟨by simp [requests],((Laws.all hx fb.scan).absent_iff.mp h.2.2.1).2⟩
  | sign k s =>
    exact ⟨hr,by simp [extras],(Guarded.all (tallies.form_all hx fb) hx lengthF k s).mp h⟩
  | _ => contradiction

theorem get (ht : m.stream.checked (row W d m n p) t)
    (inv : invariant i t q) (hx : x.isName)
    (hm : GuardMark.marked lengthF p n d (m.R.word [.all] ⋄ x ⋄ b))
    (node : (layout W).node (Names.graph W m) t (m.R.word [.all] ⋄ x ⋄ b) z)
    (r : Request) (hr : r ∈ requests i) (hg : guarded r)
    (h : needed i (m.R.word [.all] ⋄ x ⋄ b) r) :
    ∃ tr ∈ patterns, ∃ (ρ : Nat → m.R.Word) (a u v w : m.R.Word),
      ρ 0 = x ∧ Valid tr ρ ∧ b = m.R.word [.imp] ⋄ tr.eval ρ ⋄ a ∧
      tallies.form m a ∧ Names.graph W m x u ∧ m.stream.lookup t (tr.eval ρ) v ∧
      m.stream.lookup t a w ∧ m.stream.member q (cert i w (rankReq i r)) ∧
      (∀ {s g}, tree.reach m n s (tr.eval ρ) g → GuardMark.marked lengthF p n d g) ∧
      z = pair W .all u (pair W .imp v w) ∧ m.stream.lookup t b (pair W .imp v w) ∧
      ∀ s ∈ extras r, m.stream.member q (cert i (pair W .imp v w) s) := by
  have sound : Layout.NameSound m (Names.graph W m) := fun e => (Names.graph_out e).1
  obtain ⟨u,y,hu,hy,rfl⟩ := Layout.node_binary sound node (j := false) (l := true) rfl hx
  obtain ⟨fb,ly⟩ := Layout.input_form hy
  obtain ⟨rank,side,g,a,rfl,fg,guard,fa,need⟩ := needed_out hx fb r hr hg h
  obtain ⟨im,marked⟩ := GuardMark.closure hm guard fg fa
  obtain ⟨tr,he,ρ,eq,valid,rfl⟩ := guard_iff.mp guard
  obtain ⟨v,w,hv,hw,rfl⟩ := Layout.node_binary sound (node_at ht ly im)
    (j := true) (l := true) rfl fg
  have lw := (Layout.input_form hw).2
  refine ⟨tr,he,ρ,a,u,v,w,eq,valid,rfl,fa,hu,(Layout.input_form hv).2,lw,?_,marked,
    rfl,ly,?_⟩
  · obtain ⟨j,hj⟩ := lw
    exact inv.2 j _ _ hj _ rank need
  · obtain ⟨j,hj⟩ := ly
    intro s hs
    exact inv.2 j _ _ hj s (side s hs).1 (side s hs).2

end
end SIT.FragNode.GBind

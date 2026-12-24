import SIT.BodyPass
import SIT.TypedIntro

/-!
# Reading individual marked descriptions

Earlier lookups recorded by a row still hold in the full table. Read
the unique tag and each argument by prefix-freeness. These statements
apply also to words of nonstandard length.
-/

namespace SIT.BodyPass.Layout
open Semantics.RingOps Scan Words
open Scan.Grammar (Tallies slots)
open Param (Model)

variable {L : Layout} {T : Tallies} {m : Model} {n : m.D} {r t p a b c u v x y z : m.R.Word}
    {d : Tok} {k i : Nat} {j l s : Bool}

def Kind (T : Tallies) (m : Model) (j : Bool) (x : m.R.Word) :=
  if j then T.form m x else x.isName

theorem kind_prefix (hx : Kind T m j a) (hy : Kind T m j b) (h : a ⋄ u = b ⋄ v) :
    a = b ∧ u = v := by
  cases j
  · exact Word.name_prefix m.ind hx hy h
  · exact Scan.Grammar.Tallies.form.prefix hx hy h

theorem input_kind (h : L.input T m n r j a b) : Kind T m j a := by
  cases j
  · exact (show NameDescriptions.Describes L.vars n a b from h).out.1
  · have f : T.markGrammar.form m n a ∧ (m.R.stream m.ind).lookup r a b := h
    exact f.1.2

theorem row_pref (h : (m.R.stream m.ind).row t r a b) : Pref r t := by
  obtain ⟨_,_,_,_,_,v,he⟩ := h
  rw [he]
  unfold Lines.Stream.push
  exact (((((((Pref.refl r).extend _).extend _).extend _).extend _).extend _).extend _).extend _

theorem input_extend (h : L.input T m n r j a b) (e : Pref r t) :
    L.input T m n t j a b := by
  cases j
  · exact h
  · obtain ⟨x,rfl⟩ := e
    have f : T.markGrammar.form m n a ∧ (m.R.stream m.ind).lookup r a b := h
    obtain ⟨hf,w,hw⟩ := f
    exact ⟨hf,w,(m.R.stream m.ind).row_left hw⟩

theorem parts_extend {bs : List Bool} (h : L.parts T m n r d bs x y) (e : Pref r t) :
    L.parts T m n t d bs x y := by
  induction bs generalizing x y with
  | nil => exact h
  | cons j bs ih =>
    obtain ⟨a,u,hx,z,v,hy,hz,hv⟩ := h
    exact ⟨a,u,hx,z,v,hy,input_extend hz e,ih hv⟩

theorem node_extend (h : L.node T m n r a b) (e : Pref r t) :
    L.node T m n t a b := by
  obtain ⟨d,hd,x,y,hx,hy,h⟩ := h
  exact ⟨d,hd,x,y,hx,hy,parts_extend h e⟩

theorem node_at (h : (m.R.stream m.ind).checked (fun r => L.row T m n r k p) t)
    (lookup : (m.R.stream m.ind).lookup t a b)
    (marked : T.markGrammar.tree.marked m n p i a) (hi : i ≤ k) :
    L.node T m n t a b := by
  obtain ⟨r,hr⟩ := lookup
  have rule := (h.2.2 r a b hr).1
  exact node_extend
    (rule.resolve_right (fun hn => hn.1 (ModelMark.Tree.marked_mono marked hi))).2
    (row_pref hr)

theorem node_tag (h : L.node T m n t (m.R.word [d] ⋄ x) y) :
    ∃ z, y = m.R.word (L.header d) ⋄ z ∧ L.parts T m n t d (slots d) x z := by
  obtain ⟨f,_,u,z,hx,hy,h⟩ := h
  obtain ⟨he,rfl⟩ := Word.same_cut m.ind hx rfl
  cases List.cons.inj (m.R.word_inj he) |>.1
  exact ⟨z,hy,h⟩

theorem parts_single (h : L.parts T m n t d [j] a y) :
    ∃ u, L.input T m n t j a u ∧ y = m.R.word (L.pre d 0) ⋄ u := by
  obtain ⟨x,v,hx,u,z,hy,hu,h⟩ := h
  obtain ⟨rfl,rfl⟩ := (show v = (m.R.stream m.ind).empty ∧ z = (m.R.stream m.ind).empty from h)
  rw [rightId] at hx hy
  exact ⟨u,hx.symm ▸ hu,hy⟩

theorem parts_pair (h : L.parts T m n t d [j,l] (a ⋄ b) y) (ha : Kind T m j a) :
    ∃ u v, L.input T m n t j a u ∧ L.input T m n t l b v ∧
      y = m.R.word (L.pre d 1) ⋄ u ⋄ m.R.word (L.pre d 0) ⋄ v := by
  obtain ⟨x,w,hx,u,z,hy,hu,h⟩ := h
  obtain ⟨rfl,rfl⟩ := kind_prefix ha (input_kind hu) hx
  obtain ⟨v,hv,rfl⟩ := parts_single h
  exact ⟨u,v,hu,hv,hy⟩

theorem node_unary (h : L.node T m n t (m.R.word [d] ⋄ a) y) (e : slots d = [j]) :
    ∃ u, L.input T m n t j a u ∧
      y = m.R.word (L.header d) ⋄ m.R.word (L.pre d 0) ⋄ u := by
  obtain ⟨z,rfl,parts⟩ := node_tag h
  rw [e] at parts
  obtain ⟨u,hu,rfl⟩ := parts_single parts
  exact ⟨u,hu,rfl⟩

theorem node_binary (h : L.node T m n t (m.R.word [d] ⋄ a ⋄ b) y)
    (e : slots d = [j,l]) (ha : Kind T m j a) :
    ∃ u v, L.input T m n t j a u ∧ L.input T m n t l b v ∧
      y = m.R.word (L.header d) ⋄ m.R.word (L.pre d 1) ⋄ u ⋄ m.R.word (L.pre d 0) ⋄ v := by
  obtain ⟨z,rfl,parts⟩ := node_tag h
  rw [e] at parts
  obtain ⟨u,v,hu,hv,rfl⟩ := parts_pair parts ha
  exact ⟨u,v,hu,hv,rfl⟩

theorem node_ternary (h : L.node T m n t (m.R.word [d] ⋄ a ⋄ b ⋄ c) y)
    (e : slots d = [j,l,s]) (ha : Kind T m j a) (hb : Kind T m l b) :
    ∃ u v w, L.input T m n t j a u ∧ L.input T m n t l b v ∧ L.input T m n t s c w ∧
      y = m.R.word (L.header d) ⋄ m.R.word (L.pre d 2) ⋄ u ⋄ m.R.word (L.pre d 1) ⋄
        v ⋄ m.R.word (L.pre d 0) ⋄ w := by
  obtain ⟨z,rfl,parts⟩ := node_tag h
  rw [e] at parts
  obtain ⟨x,q,hx,u,g,hz,hu,hp⟩ := parts
  obtain ⟨rfl,rfl⟩ := kind_prefix ha (input_kind hu) hx
  obtain ⟨v,w,hv,hw,rfl⟩ := parts_pair hp hb
  exact ⟨u,v,w,hu,hv,hw,by rw [hz]; rfl⟩

theorem input_name {i : Nat} (h : L.input T m n t false (m.R.word (varWord i)) u) :
    u = m.R.word (word (NameDescriptions.desc L.vars (Names.encode i))) :=
  NameDescriptions.Describes.standard i h

theorem input_form (h : L.input T m n t true a u) :
    T.markGrammar.form m n a ∧ (m.R.stream m.ind).lookup t a u := h

end SIT.BodyPass.Layout

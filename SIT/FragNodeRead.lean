import SIT.FragNodeBuild

/-!
# Reading individual marked descriptions

Earlier lookups recorded by a row still hold in the full table. Read
the unique tag and each argument by prefix-freeness. These statements
apply also to words of nonstandard length.
-/

namespace SIT.FragNode.Layout
open Semantics.RingOps FragScan Words
open FragScan.Grammar (tallies slots)
open FragTable (Model)

def NameSound (m : Model) (N : m.R.Word → m.R.Word → Prop) :=
  ∀ {a b}, N a b → a.isName

def NameStandard (m : Model) (W : List Nat) (N : m.R.Word → m.R.Word → Prop) :=
  ∀ {i z}, N (m.R.word (varWord i)) z → z = m.R.word (word (ref W i))

variable {L : Layout} {m : Model} {N : m.R.Word → m.R.Word → Prop}
    {r t a b c u v x y : m.R.Word} {d : Tok} {j l s : Bool} {W : List Nat}

def Kind (m : Model) (j : Bool) (x : m.R.Word) :=
  if j then tallies.form m x else x.isName

theorem kind_prefix (hx : Kind m j a) (hy : Kind m j b) (h : a ⋄ u = b ⋄ v) :
    a = b ∧ u = v := by
  cases j
  · exact FragWord.Word.name_prefix m.ind hx hy h
  · exact FragScan.Grammar.Tallies.form.prefix hx hy h

theorem input_kind (hN : NameSound m N) (h : input N r j a b) : Kind m j a := by
  cases j
  · exact hN h
  · have f : tallies.form m a ∧ m.stream.lookup r a b := h
    exact f.1

theorem row_pref (h : m.stream.row t r a b) : Pref r t := by
  obtain ⟨_,_,_,_,_,v,he⟩ := h
  rw [he]
  unfold Lines.Stream.push
  exact (((((((Pref.refl r).extend _).extend _).extend _).extend _).extend _).extend _).extend _

theorem input_extend (h : input N r j a b) (e : Pref r t) :
    input N t j a b := by
  cases j
  · exact h
  · obtain ⟨x,rfl⟩ := e
    have f : tallies.form m a ∧ m.stream.lookup r a b := h
    obtain ⟨hf,w,hw⟩ := f
    exact ⟨hf,w,m.stream.row_left hw⟩

theorem parts_extend {bs : List Bool} (h : L.parts N r d bs x y) (e : Pref r t) :
    L.parts N t d bs x y := by
  induction bs generalizing x y with
  | nil => exact h
  | cons j bs ih =>
    obtain ⟨a,u,hx,z,v,hy,hz,hv⟩ := h
    exact ⟨a,u,hx,z,v,hy,input_extend hz e,ih hv⟩

theorem node_extend (h : L.node N r a b) (e : Pref r t) :
    L.node N t a b := by
  obtain ⟨d,hd,x,y,hx,hy,h⟩ := h
  exact ⟨d,hd,x,y,hx,hy,parts_extend h e⟩

theorem node_tag (h : L.node N t (m.R.word [d] ⋄ x) y) :
    ∃ z, y = m.R.word (L.header d) ⋄ z ∧ L.parts N t d (slots d) x z := by
  obtain ⟨f,_,u,z,hx,hy,h⟩ := h
  obtain ⟨he,rfl⟩ := FragWord.Word.same_cut m.ind hx rfl
  cases List.cons.inj (m.R.word_inj he) |>.1
  exact ⟨z,hy,h⟩

theorem parts_single (h : L.parts N t d [j] a y) :
    ∃ u, input N t j a u ∧ y = m.R.word (L.pre d 0) ⋄ u := by
  obtain ⟨x,v,hx,u,z,hy,hu,h⟩ := h
  obtain ⟨rfl,rfl⟩ := (show v = m.stream.empty ∧ z = m.stream.empty from h)
  rw [rightId] at hx hy
  exact ⟨u,hx.symm ▸ hu,hy⟩

theorem parts_pair (hN : NameSound m N) (h : L.parts N t d [j,l] (a ⋄ b) y) (ha : Kind m j a) :
    ∃ u v, input N t j a u ∧ input N t l b v ∧
      y = m.R.word (L.pre d 1) ⋄ u ⋄ m.R.word (L.pre d 0) ⋄ v := by
  obtain ⟨x,w,hx,u,z,hy,hu,h⟩ := h
  obtain ⟨rfl,rfl⟩ := kind_prefix ha (input_kind hN hu) hx
  obtain ⟨v,hv,rfl⟩ := parts_single h
  exact ⟨u,v,hu,hv,hy⟩

theorem node_unary (h : L.node N t (m.R.word [d] ⋄ a) y) (e : slots d = [j]) :
    ∃ u, input N t j a u ∧
      y = m.R.word (L.header d) ⋄ m.R.word (L.pre d 0) ⋄ u := by
  obtain ⟨z,rfl,parts⟩ := node_tag h
  rw [e] at parts
  obtain ⟨u,hu,rfl⟩ := parts_single parts
  exact ⟨u,hu,rfl⟩

theorem node_binary (hN : NameSound m N) (h : L.node N t (m.R.word [d] ⋄ a ⋄ b) y)
    (e : slots d = [j,l]) (ha : Kind m j a) :
    ∃ u v, input N t j a u ∧ input N t l b v ∧
      y = m.R.word (L.header d) ⋄ m.R.word (L.pre d 1) ⋄ u ⋄ m.R.word (L.pre d 0) ⋄ v := by
  obtain ⟨z,rfl,parts⟩ := node_tag h
  rw [e] at parts
  obtain ⟨u,v,hu,hv,rfl⟩ := parts_pair hN parts ha
  exact ⟨u,v,hu,hv,rfl⟩

theorem node_ternary (hN : NameSound m N) (h : L.node N t (m.R.word [d] ⋄ a ⋄ b ⋄ c) y)
    (e : slots d = [j,l,s]) (ha : Kind m j a) (hb : Kind m l b) :
    ∃ u v w, input N t j a u ∧ input N t l b v ∧ input N t s c w ∧
      y = m.R.word (L.header d) ⋄ m.R.word (L.pre d 2) ⋄ u ⋄ m.R.word (L.pre d 1) ⋄
        v ⋄ m.R.word (L.pre d 0) ⋄ w := by
  obtain ⟨z,rfl,parts⟩ := node_tag h
  rw [e] at parts
  obtain ⟨x,q,hx,u,g,hz,hu,hp⟩ := parts
  obtain ⟨rfl,rfl⟩ := kind_prefix ha (input_kind hN hu) hx
  obtain ⟨v,w,hv,hw,rfl⟩ := parts_pair hN hp hb
  exact ⟨u,v,w,hu,hv,hw,by rw [hz]; rfl⟩

theorem input_name (hN : NameStandard m W N) {i : Nat}
    (h : input N t false (m.R.word (varWord i)) u) :
    u = m.R.word (word (ref W i)) := hN h

theorem input_form (h : input N t true a u) :
    tallies.form m a ∧ m.stream.lookup t a u := h

end SIT.FragNode.Layout

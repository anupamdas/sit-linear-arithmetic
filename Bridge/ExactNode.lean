import Bridge.NodeLayout
import Bridge.BuildNames

/-!
# Reading a description of a fixed node

Literal constructor recognition identifies each argument using prefix
uniqueness of names and formulas. This direction does not presume that
the table gives a unique answer on arbitrary keys.
-/
namespace SIT.Sharp.Recast.Build
variable [View]
open Grammar Words
open FragNode (Layout)
noncomputable section
variable {m : World} {L : Layout} {N T : Map m} {x y z v : m.R.Word}
  {i j k : Bool} {d : Tok} {bs : List Bool} {A B C : Fm}

def FixedArg (N T : Map m) (i : Bool) (x : m.R.Word) (A : Fm) :=
  (if i then tallies.form m x else x.isName) ∧
    ∀ y, input N T i x y → y = m.R.word (word A)

omit [View] in
theorem FixedArg.split (h : FixedArg N T i x A)
    (r : parts L N T d (i :: bs) (x ⋄ y) v) :
    ∃ u, v = m.R.word (L.pre d bs.length) ⋄ m.R.word (word A) ⋄ u ∧
      parts L N T d bs y u := by
  obtain ⟨a,b,e,z,u,rfl,hz,rest⟩ := r
  have eq : x = a ∧ y = b := by
    cases i
    · exact FragWord.Word.name_prefix m.ind h.1 hz.1 e
    · exact (show tallies.form m x from h.1).prefix hz.1 e
  obtain ⟨rfl,rfl⟩ := eq
  rw [h.2 _ hz]
  exact ⟨u,rfl,rest⟩

omit [View] in
theorem FixedArg.last (h : FixedArg N T i x A)
    (r : parts L N T d [i] x v) :
    v = m.R.word (L.pre d 0) ⋄ m.R.word (word A) := by
  have ext : parts L N T d [i] (x ⋄ m.stream.empty) v := by rwa [rightId]
  obtain ⟨u,eq,r⟩ := h.split ext
  rw [eq,r.2,rightId]
  rfl

omit [View] in
private theorem remove_tag (r : node L N T (m.R.word [d] ⋄ x) v) :
    ∃ u, v = m.R.word (L.header d) ⋄ u ∧ parts L N T d (slots d) x u := by
  obtain ⟨e,_,w,u,eq,rfl,h⟩ := r
  obtain ⟨ed,rfl⟩ := FragWord.Word.same_cut m.ind eq rfl
  cases (List.cons.inj (m.R.word_inj ed)).1
  exact ⟨u,rfl,h⟩

variable {W : List Nat}

omit [View] in
private theorem slot_count (d : Tok) : (FragScan.Grammar.slots d) = slots d := by
  cases d <;> rfl

theorem fixed_unary (count : slots d = [i]) (hx : FixedArg N T i x A)
    (r : node (Node.layout W) N T (m.R.word [d] ⋄ x) v) :
    v = m.R.word (word (Node.unary W d A)) := by
  obtain ⟨u,e,h⟩ := remove_tag r
  rw [count] at h
  rw [e,hx.last h,Node.word_unary W d (by rw [slot_count,count]; rfl)]
  simp only [FragWord.word_append m.R m.ind,assoc]

theorem fixed_binary (count : slots d = [i,j]) (hx : FixedArg N T i x A)
    (hy : FixedArg N T j y B)
    (r : node (Node.layout W) N T (m.R.word [d] ⋄ x ⋄ y) v) :
    v = m.R.word (word (Node.binary W d A B)) := by
  obtain ⟨u,e,h⟩ := remove_tag r
  rw [count] at h
  obtain ⟨w,rfl,h2⟩ := hx.split h
  rw [e,hy.last h2,Node.word_binary W d (by rw [slot_count,count]; rfl)]
  simp only [FragWord.word_append m.R m.ind,assoc,List.length_cons,List.length_nil]

theorem fixed_ternary (count : slots d = [i,j,k]) (hx : FixedArg N T i x A)
    (hy : FixedArg N T j y B) (hz : FixedArg N T k z C)
    (r : node (Node.layout W) N T (m.R.word [d] ⋄ x ⋄ y ⋄ z) v) :
    v = m.R.word (word (Node.ternary W d A B C)) := by
  obtain ⟨u,e,h⟩ := remove_tag r
  rw [count] at h
  obtain ⟨w,rfl,h2⟩ := hx.split h
  obtain ⟨f,rfl,h3⟩ := hy.split h2
  rw [e,hz.last h3,Node.word_ternary W d (by rw [slot_count,count]; rfl)]
  simp only [FragWord.word_append m.R m.ind,assoc,List.length_cons,List.length_nil]

theorem FixedArg.formula (b : Fm)
    (h : ∀ y, T (m.R.word (word b)) y → y = m.R.word (word (Node.desc W b))) :
    FixedArg N T true (m.R.word (word b)) (Node.desc W b) :=
  ⟨tallies.form_word b,fun y v => h y v.2⟩

theorem FixedArg.name {a b r : m.D} (W : List Nat)
    (g : Budget.Block m.h (m.O.len a) b r) (n : Nat) :
    FixedArg (Names.Graph W m a b r) T false (m.R.word (varWord n)) (Node.ref W n) :=
  ⟨FragWord.Word.var_name m.ind m.R n,fun _ h => Names.Graph.standard g n h.2⟩

end
end SIT.Sharp.Recast.Build

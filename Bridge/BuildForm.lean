import Bridge.DescriptionData
import Bridge.NameForm

/-! # Formation of a description from the descriptions of smaller arguments

The proof uses one, two, or three actual formula words as inputs.
The standard prefix of the result is kept separate so that the
template argument may later use the raw body. -/
namespace SIT.Sharp.Recast.Build
variable [View]
open Words Form Node FragModal FragModal.Model Grammar
open Recast.Names (Valid wrappedWord)
open QNames (headers)
noncomputable section
variable {m : World} {a b c x y : m.R.Word} {W : List Nat}
   {N T : Map m} {d : Tok}

def Wrapped (W : List Nat) (b : m.R.Word) :=
  ∃ v, b = wrappedWord W v ∧ Valid v

theorem Wrapped.valid (h : Wrapped W b) : Valid b := by
  obtain ⟨v,rfl,hv⟩ := h
  exact hv.wrap W

omit [View] in
private theorem app (a b : List Tok) : m.R.word (a++b) = m.R.word a ⋄ m.R.word b :=
  FragWord.word_append m.R m.ind a b

omit [View] in
private theorem av (m : World) : m.R.word [.all,.v,.imp] =
    m.R.word [.all] ⋄ m.R.word (varWord 0) ⋄ m.R.word [.imp] :=
  (app (m:=m) [.all] [.v,.imp]).trans
    (congrArg (FragWord.Word.cat m.ind (m.R.word [.all])) (app (m:=m) [.v] [.imp]))

omit [View] in
private theorem na (m : World) : m.R.word [.neg,.all] = m.R.word [.neg] ⋄ m.R.word [.all] :=
  app (m:=m) [.neg] [.all]
omit [View] in
private theorem ni (m : World) : m.R.word [.neg,.imp] = m.R.word [.neg] ⋄ m.R.word [.imp] :=
  app (m:=m) [.neg] [.imp]

private def atRaw {P : Type} (i : P) (k : Nat) : Form P := all 0 (imp (Form.eq 0 k) (.hole i 0))

private theorem one (W : List Nat) (h : (slots d).length=1) (ha : Valid a) :
    Wrapped W (m.R.word ((layout W).header d) ⋄ m.R.word ((layout W).pre d 0) ⋄ a) := by
  let A := ex 2 (conj (embed (ctor1 d).body) (atRaw () 2))
  refine ⟨_,?_,Valid.print (f:=fun _ : Unit => a) (fun _ => ha) A⟩
  have hd : (layout W).header d = headers W ++ binder 2 ++
      ([.neg,.imp] ++ word (ctor1 d).body ++ [.neg]) := by
    change header W d = _
    rw [header,show (FragScan.Grammar.slots d).length=1 from by cases d <;> exact h]
  have h₁ : (layout W).pre d 0 = [.all,.v,.imp] ++ word (Form.eq 0 2) := by
    change pre d 0 = _
    rw [pre,show (FragScan.Grammar.slots d).length=1 from by cases d <;> exact h]
    rfl
  simp only [hd,h₁,A,atRaw,ex,conj,binder,wrappedWord,Syntax.printed,
    assoc,app,na,ni,av,FragWord.Word.cat_assoc,print,print_embed,Form.eq,word]
  rfl

private theorem two (W : List Nat) (h : (slots d).length=2) (ha : Valid a) (hb : Valid b) :
    Wrapped W (m.R.word ((layout W).header d) ⋄ m.R.word ((layout W).pre d 1) ⋄ a ⋄
      m.R.word ((layout W).pre d 0) ⋄ b) := by
  let A := ex 2 (ex 3 (conj (embed (ctor d).body) (conj (atRaw false 2) (atRaw true 3))))
  let f := fun i : Bool => if i then b else a
  have inputs : ∀ i, Valid (f i) := by
    intro i
    cases i
    · exact ha
    · exact hb
  refine ⟨_,?_,Valid.print (f:=f) inputs A⟩
  have h' : (FragScan.Grammar.slots d).length=2 := by cases d <;> exact h
  have hd : (layout W).header d = headers W ++ binder 2 ++
      (binder 3 ++ [.neg,.imp] ++ word (ctor d).body ++ [.neg]) := by
    change header W d = _
    rw [header,h']
  have h₁ : (layout W).pre d 1 = [.neg,.imp] ++ [.all,.v,.imp] ++ word (Form.eq 0 2) := by
    change pre d 1 = _
    rw [pre,h']
    rfl
  have h₂ : (layout W).pre d 0 = [.neg] ++ [.all,.v,.imp] ++ word (Form.eq 0 3) := by
    change pre d 0 = _
    rw [pre,h']
    rfl
  simp only [hd,h₁,h₂,A,atRaw,ex,conj,binder,wrappedWord,Syntax.printed,
    assoc,app,na,ni,av,FragWord.Word.cat_assoc,print,print_embed,Form.eq,word]
  rfl

private theorem three (W : List Nat) (h : (slots d).length=3)
    (ha : Valid a) (hb : Valid b) (hc : Valid c) :
    Wrapped W (m.R.word ((layout W).header d) ⋄ m.R.word ((layout W).pre d 2) ⋄ a ⋄
      m.R.word ((layout W).pre d 1) ⋄ b ⋄ m.R.word ((layout W).pre d 0) ⋄ c) := by
  let A := ex 2 (ex 3 (ex 4 (conj (embed (ctor3 d).body)
    (conj (atRaw none 2) (conj (atRaw (some false) 3) (atRaw (some true) 4))))))
  let f := fun i : Option Bool => match i with | none => a | some false => b | some true => c
  have inputs : ∀ i, Valid (f i) := by
    rintro (_|(_|_))
    · exact ha
    · exact hb
    · exact hc
  refine ⟨_,?_,Valid.print (f:=f) inputs A⟩
  have h' : (FragScan.Grammar.slots d).length=3 := by cases d <;> exact h
  have hd : (layout W).header d = headers W ++ binder 2 ++
      (binder 3 ++ binder 4 ++ [.neg,.imp] ++ word (ctor3 d).body ++ [.neg]) := by
    change header W d = _
    rw [header,h']
  have h₁ : (layout W).pre d 2 = [.neg,.imp] ++ [.all,.v,.imp] ++ word (Form.eq 0 2) := by
    change pre d 2 = _
    rw [pre,h']
    rfl
  have h₂ : (layout W).pre d 1 = [.neg] ++ [.neg,.imp] ++ [.all,.v,.imp] ++ word (Form.eq 0 3) := by
    change pre d 1 = _
    rw [pre,h']
    rfl
  have h₃ : (layout W).pre d 0 = [.neg] ++ [.all,.v,.imp] ++ word (Form.eq 0 4) := by
    change pre d 0 = _
    rw [pre,h']
    rfl
  simp only [hd,h₁,h₂,h₃,A,atRaw,ex,conj,binder,wrappedWord,Syntax.printed,
    assoc,app,na,ni,av,FragWord.Word.cat_assoc,print,print_embed,Form.eq,word]
  rfl

private def validParts (W : List Nat) (d : Tok) : Nat → m.R.Word → Prop
  | 0, y => y = m.stream.empty
  | n+1, y => ∃ v t, y = m.R.word ((layout W).pre d n) ⋄ v ⋄ t ∧ Valid v ∧ validParts W d n t

private theorem parts_valid {bs : List Bool} {j : m.D}
    (names : ∀ a b, N a b → Valid b)
    (access : ∀ a b, m.R.LT (m.h.size a) j → T a b → Valid b)
    (small : m.R.LT (m.h.size x) j) (h : parts (layout W) N T d bs x y) :
    validParts W d bs.length y := by
  induction bs generalizing x y with
  | nil => exact h.2
  | cons i is ih =>
    obtain ⟨v,r,rfl,z,s,rfl,inp,rest⟩ := h
    rw [size_cat] at small
    refine ⟨z,s,rfl,?_,ih (m.R.lt_of_le_of_lt (m.R.le_add_left ..) small) rest⟩
    cases i
    · exact names v z inp.2
    · exact access v z (m.R.lt_of_le_of_lt (m.R.le_add_right ..) small) inp.2

private theorem of_parts (hd : d ∈ formTags) (h : validParts W d (slots d).length y) :
    Wrapped W (m.R.word ((layout W).header d) ⋄ y) := by
  have width : (slots d).length = 1 ∨ (slots d).length = 2 ∨ (slots d).length = 3 := by
    revert hd
    cases d <;> decide
  rcases width with h'|h'|h' <;> rw [h'] at h
  · obtain ⟨a,t,rfl,ha,ht⟩ := h
    rw [show t = m.stream.empty from ht,rightId]
    exact one W h' ha
  · obtain ⟨a,_,rfl,ha,b,t,rfl,hb,ht⟩ := h
    rw [show t = m.stream.empty from ht,rightId]
    exact two W h' ha hb
  · obtain ⟨a,_,rfl,ha,b,_,rfl,hb,c,t,rfl,hc,ht⟩ := h
    rw [show t = m.stream.empty from ht,rightId]
    exact three W h' ha hb hc

theorem body.wrapped {M : m.R.Word → Prop}
    (names : ∀ a b, N a b → Valid b)
    (access : ∀ a b, m.R.LT (m.h.size a) (m.h.size x) → T a b → Valid b)
    (h : body (layout W) N T M x y) : Wrapped W y := by
  rcases h with ⟨_,d,hd,u,v,rfl,rfl,h⟩|⟨_,rfl⟩
  · refine of_parts hd (parts_valid names access ?_ h)
    rw [size_cat,size_token,m.R.add_comm]
    exact (m.R.lt_iff ..).mpr (m.R.refl _)
  · let A := ex 2 (ex 3 (conj (ctor .eq).body (conj
      (QNames.atArg (ref W 0) 2) (QNames.atArg (ref W 0) 3))))
    change Wrapped W (m.R.word (word (QNames.wrapped W A)))
    rw [QNames.word_wrap,app]
    exact ⟨_,rfl,((Syntax.closed m).form (m.R.word_code _)).mpr ⟨_,rfl⟩,
      FragWord.word_clean m.R m.ind _⟩

end
end SIT.Sharp.Recast.Build

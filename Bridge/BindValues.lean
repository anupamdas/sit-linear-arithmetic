import Bridge.BindExact

/-! # Arguments of an actual universal-certificate program -/
namespace SIT.Sharp.Recast.Node.Bind
variable [View]
open Grammar Words FragLengthGraph Build FragDef
open Recast.Names (wrappedWord)
noncomputable section
variable {m : World} {p a b c B q v w : m.R.Word} {d : Nat} {W : List Nat}
    {u : Data p d W} {ρ : Nat → m.R.Word} {r t : Tree} {j : Nat}
    {f g : P → m.R.Word} {i : P}

def tail (t : Tree) (ρ : Nat → m.R.Word) (a : m.R.Word) :=
  m.R.word [.imp] ⋄ t.eval ρ ⋄ a

def keys (t : Tree) : List P := body :: tailKey :: binderKey :: t.nodes.map key

def source (t : Tree) (ρ : Nat → m.R.Word) (a : m.R.Word) : P → m.R.Word
  | none => a
  | some none => tail t ρ a
  | some (some r) => r.eval ρ

def isForm : P → Bool
  | none | some none => true
  | some (some r) => r.flag

def Arg (u : Data p d W) (t : Tree) (ρ : Nat → m.R.Word) (a : m.R.Word)
    (i : P) (v : m.R.Word) :=
  if isForm i then u.get (source t ρ a i) (wrappedWord W v)
  else u.name (source t ρ a i) (wrappedWord W v)

def Values (u : Data p d W) (t : Tree) (ρ : Nat → m.R.Word)
    (a : m.R.Word) (f : P → m.R.Word) :=
  ∃ v, Arg u t ρ a body v ∧ Gather (keys t) (Arg u t ρ a) v f

theorem Arg.unique (h : Arg u t ρ a i v) (k : Arg u t ρ a i w) : v = w := by
  unfold Arg at h k
  split at h <;> rename_i e
  · rw [if_pos e] at k
    exact m.stream.leftCancel (u.single h k)
  · rw [if_neg e] at k
    exact m.stream.leftCancel (Recast.Names.Graph.functional u.names W h k)

theorem Values.unique (h : Values u t ρ a f) (k : Values u t ρ a g) : f=g := by
  obtain ⟨_,a,b,c⟩ := h
  obtain ⟨_,x,y,z⟩ := k
  funext i
  by_cases e : i ∈ keys t
  · exact (b _ e).unique (y _ e)
  · rw [c _ e,z _ e,a.unique x]

theorem Values.arg (h : Values u t ρ a f) (hi : i ∈ keys t) : Arg u t ρ a i (f i) :=
  h.choose_spec.2.1 _ hi

theorem Values.child (h : Values u t ρ a f) (hr : r ∈ t.nodes) :
    Arg u t ρ a (key r) (f (key r)) :=
  h.arg (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (List.mem_map.mpr ⟨r,hr,rfl⟩))))

theorem Matches.marked (h : Matches B t ρ a) (ht : t ∈ patterns)
    (mark : Mark.marked lengthF p d B) :
    Mark.marked lengthF p d (tail t ρ a) ∧ Mark.retained lengthF p d a := by
  have e := h.binder ht
  rw [h.2.2.2] at mark
  have m := (Mark.closure mark e.2.2.2.1 e.2.2.2.2).1
  exact ⟨m,.inr ⟨_,m,true,Mark.imp_child e.2.2.1 e.2.2.2.2 true⟩⟩

theorem Matches.site (h : Matches B t ρ a) (ht : t ∈ patterns)
    (mark : Mark.marked lengthF p d B) (hi : i ∈ keys t) :
    Kind (isForm i) (source t ρ a i) ∧ Inside (source t ρ a i) B ∧
      (isForm i → Mark.retained lengthF p d (source t ρ a i)) := by
  have seen := h.marked ht mark
  have tailIn : Inside (tail t ρ a) B := by
    rw [h.2.2.2]
    exact (Inside.right ..).trans (Inside.right ..)
  simp only [keys,List.mem_cons,List.mem_map] at hi
  rcases hi with rfl|rfl|rfl|⟨r,hr,rfl⟩
  · exact ⟨h.2.2.1.1,(Inside.right ..).trans ((Inside.right ..).trans tailIn),fun _ => seen.2⟩
  · exact ⟨tallies.form_imp (h.binder ht).2.2.1 h.2.2.1.1,tailIn,fun _ => Or.inl seen.1⟩
  · exact ⟨h.2.1.1.1,h.1.1 0 (List.mem_cons_self ..),fun e => by contradiction⟩
  obtain ⟨_,g,s,b⟩ := h.info ht mark hr
  exact ⟨g,b,fun e => Or.inl (Full.head (s e))⟩

theorem values_exists (u : Data p d W) (h : Matches B t ρ a) (ht : t ∈ patterns)
    (mark : Mark.marked lengthF p d B) : ∃ f, Values u t ρ a f := by
  have exists_arg (i : P) (hi : i ∈ keys t) : ∃ v, Arg u t ρ a i v := by
    obtain ⟨kind,le,rm⟩ := h.site ht mark hi
    by_cases f : isForm i
    · exact ⟨_,by rw [Arg,if_pos f]; exact u.raw_get (rm f)⟩
    rw [Kind,if_neg f] at kind
    have g : Inside B p := Mark.retained_inside (L:=lengthF) (Or.inl mark)
    obtain ⟨_,⟨j,jx,jl,jp⟩,_⟩ := Recast.Names.Graph.names u.names W p u.nameBound
      (source t ρ a i) kind ((size_le ..).mpr (le.trans g).le)
    obtain ⟨x,hx⟩ := Recast.Names.Raw.total u.names W jl
    refine ⟨x,?_⟩
    rw [Arg,if_neg f]
    exact ⟨j,jx,jl,hx⟩
  obtain ⟨v,hv⟩ := exists_arg body (List.mem_cons_self ..)
  let f := fun i => if e : i ∈ keys t then (exists_arg i e).choose else v
  refine ⟨f,v,hv,?_,?_⟩
  · intro i hi
    simp only [f,dif_pos hi]
    exact (exists_arg _ hi).choose_spec
  · intro i hi
    exact dif_neg hi

theorem Values.sound (g : Values u t ρ a f) (h : Matches B t ρ a) (ht : t ∈ patterns)
    (mark : Mark.marked lengthF p d B) (i : P) :
    (Syntax.exam m).form (f i) ∧ Bounded (Axiom.rate W) B (f i) := by
  have basic (i : P) (v) (hi : i ∈ keys t) (arg : Arg u t ρ a i v) :
      (Syntax.exam m).form v ∧ Bounded (Axiom.rate W) B v := by
    have le := (size_le ..).mpr (h.site ht mark hi).2.1.le
    have small : m.O.le (m.h.size v) (m.h.size (wrappedWord W v)) :=
      (size_le ..).mpr (Inside.right ..).le
    unfold Arg at arg
    split at arg
    · obtain ⟨w,e,z⟩ := u.unwrap arg
      cases (show v=w from m.stream.leftCancel e)
      have r := u.linear arg
      rw [← m.h.mul_eq] at r
      exact ⟨z.1,m.R.trans small (m.R.trans r
        (m.R.mul_le_mul ((m.R.le ..).mpr (Nat.le_max_left ..)) le))⟩
    · have namelen := Recast.Names.Graph.bound u.names arg
      obtain ⟨j,_,jl,jp⟩ := arg
      obtain ⟨x,hx⟩ := Recast.Names.Raw.total u.names W jl
      cases (show v=x from m.stream.leftCancel (jp.unique u.names jl hx))
      exact ⟨(hx.valid u.names jl).1,m.R.trans small (m.R.trans
        namelen
        (m.R.mul_le_mul ((m.R.le ..).mpr (Nat.le_max_right ..)) le))⟩
  obtain ⟨v,base,atKey,other⟩ := g
  by_cases e : i ∈ keys t
  · exact basic i _ e (atKey i e)
  rw [other i e]
  exact basic body _ (List.mem_cons_self ..) base

end
end SIT.Sharp.Recast.Node.Bind

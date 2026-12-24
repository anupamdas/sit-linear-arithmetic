import Bridge.CertFacts
import Bridge.NodeLibrary
import Bridge.TermEq
import Bridge.DataRaw
import Bridge.ReplayWidth

/-! # Reading a finite tuple of immediate operands from a marked row -/
namespace SIT.Sharp.Recast.CertTape
variable [View]
open FragDef FragLengthGraph Grammar Words Node
open Recast.Names (wrappedWord)
open Node.Plain (J need wordOf)
noncomputable section
variable {m : World} {p B x y q : m.R.Word} {d : Nat} {W : List Nat}
    {u : Build.Data p d W} {t : Tok} {j : J}

def Projected (u : Build.Data p d W) (x q : m.R.Word) :=
  ∀ {v}, u.name x v → ∀ k ∈ Node.Projection.requests, k.valid m x → m.stream.member q (k.line v)

namespace Local

abbrev Triple (m : World) := J → m.R.Word

def kind (t : Tok) (j : J) := decide (need t false j = .formula)
def link (u : Build.Data p d W) (b : Bool) (x v : m.R.Word) :=
  Build.input u.name u.get b x (wrappedWord W v)

def pad (t : Tok) (x : Triple m) :=
  ∀ j : J, (slots t).length ≤ j.val → x j = x 0

def Args (u : Build.Data p d W) (B : m.R.Word) (t : Tok) (x f : Triple m) :=
  t ∈ formTags ∧ B = wordOf t x ∧ pad t x ∧ ∀ j, link u (kind t j) (x j) (f j)

def ReadyNames (u : Build.Data p d W) (B q : m.R.Word) :=
  ∀ t x f, Args u B t x f → ∀ j, kind t j = false → Projected u (x j) q

def prior (u : Build.Data p d W) (B q : m.R.Word) :=
  ∀ a, Mark.retained lengthF p d a → m.R.LT (m.h.size a) (m.h.size B) → Facts u a q

omit [View] in
theorem ix (j : J) : j = 0 ∨ j = 1 ∨ j = 2 :=
  (by decide : ∀ j : J, j = 0 ∨ j = 1 ∨ j = 2) j

omit [View] in
theorem count (h : t ∈ formTags) :
    (slots t = [kind t 0] ∧ kind t 1 = kind t 0 ∧ kind t 2 = kind t 0) ∨
    (slots t = [kind t 0,kind t 1] ∧ kind t 2 = kind t 0) ∨
    slots t = [kind t 0,kind t 1,kind t 2] := by
  cases t <;> first | decide | simp [formTags] at h

theorem link.prefix {z v r s : m.R.Word} {b : Bool} (h : link u b x v)
    (g : link u b y z) (e : x ⋄ r = y ⋄ s) : x = y ∧ r = s := by
  cases b
  · exact FragWord.Word.name_prefix m.ind h.1 g.1 e
  · exact h.1.prefix g.1 e

theorem link.unique {z v : m.R.Word} {b : Bool} (h : link u b x v) (g : link u b x z) :
    v = z := by
  cases b
  · exact m.stream.leftCancel (Names.Graph.unique u.names h.2 g.2)
  · exact m.stream.leftCancel (u.single h.2 g.2)

theorem unwrap {v : m.R.Word} {b : Bool} (h : Build.input u.name u.get b x v) :
    ∃ z, v = wrappedWord W z ∧ Names.Valid z := by
  cases b
  · obtain ⟨_,_,l,hv⟩ := h.2
    obtain ⟨y,hy⟩ := Names.Raw.total u.names W l
    exact ⟨_,hv.unique u.names l hy,hy.valid u.names l⟩
  · exact u.unwrap h.2

theorem link.valid {v : m.R.Word} {b : Bool} (h : link u b x v) :
    tallies.form m v := by
  obtain ⟨z,e,g⟩ := unwrap (u := u) h
  rw [show v=z from m.stream.leftCancel e]
  exact g.1

def triple (a b c : m.R.Word) (j : J) := if j=0 then a else if j=1 then b else c

theorem exists_args (h : Mark.marked lengthF p d B) (u : Build.Data p d W) :
    ∃ t x f, Args u B t x f := by
  obtain ⟨_,t,tag,z,r,rfl,_,ps⟩ := (u.term_equation (.inl h)).resolve_right (fun g => g.1 h)
  rcases count tag with ⟨e,e1,e2⟩|⟨e,e2⟩|e
  · rw [e] at ps
    obtain ⟨a,_,rfl,X,_,_,ha,rfl,_⟩ := ps
    obtain ⟨v,rfl,_⟩ := unwrap (u := u) ha
    refine ⟨t,fun _ => a,fun _ => v,tag,?_,fun _ _ => rfl,?_⟩
    · rw [rightId,wordOf,Plain.payload,e]; rfl
    intro i
    rcases ix i with rfl|rfl|rfl
    · exact ha
    · rw [e1]; exact ha
    · rw [e2]; exact ha
  · rw [e] at ps
    obtain ⟨a,_,rfl,X,_,_,ha,b,_,rfl,Y,_,_,hb,rfl,_⟩ := ps
    obtain ⟨v,rfl,_⟩ := unwrap (u := u) ha
    obtain ⟨w,rfl,_⟩ := unwrap (u := u) hb
    refine ⟨t,triple a b a,triple v w v,tag,?_,?_,?_⟩
    · rw [rightId,wordOf,Plain.payload,e]; rfl
    · intro i
      rw [e]
      rcases ix i with rfl|rfl|rfl <;> first | exact fun _ => rfl | exact fun z => False.elim ((by decide : ¬ 2 ≤ 1) z)
    intro i
    rcases ix i with rfl|rfl|rfl
    · exact ha
    · exact hb
    · rw [e2]; exact ha
  · rw [e] at ps
    obtain ⟨a,_,rfl,X,_,_,ha,b,_,rfl,Y,_,_,hb,c,_,rfl,Z,_,_,hc,rfl,_⟩ := ps
    obtain ⟨v,rfl,_⟩ := unwrap (u := u) ha
    obtain ⟨w,rfl,_⟩ := unwrap (u := u) hb
    obtain ⟨s,rfl,_⟩ := unwrap (u := u) hc
    refine ⟨t,triple a b c,triple v w s,tag,?_,?_,?_⟩
    · rw [rightId,wordOf,Plain.payload,e]; rfl
    · intro i
      rw [e]
      exact fun e => False.elim ((Nat.not_le_of_gt i.isLt) e)
    intro i
    rcases ix i with rfl|rfl|rfl
    · exact ha
    · exact hb
    · exact hc

end Local
end
end SIT.Sharp.Recast.CertTape

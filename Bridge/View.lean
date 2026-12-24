import Bridge.Label
import SIT.LiftEnd
import SIT.SharpNodeTests

/-!
# A definable copy of sharp arithmetic for the singleton templates

Variables of the output derivation range over the whole ambient model.
A certified singleton selects a code in the indicated internal model.
We keep the interpretation as a parameter to allow iterated interpretations.
-/
namespace SIT.Sharp.Recast
open Semantics Form Words FragModal
noncomputable section

structure Outside extends Blocks.World where
  poly : Blocks.PInduction O

abbrev Outside.M (m : Outside) := m.O.graphs


class View where
  core : Outside → World
  project : ∀ m, (core m).D → m.D
  inject : ∀ (m) {a b}, project m a = project m b → a=b
  number : ∀ m n, m.std.emb n = project m ((core m).R.emb n)
  guard : List Nat → Fm → Fm
  wf : ∀ l a, a.WF → (guard l a).WF
  fresh : ∀ l a i, i ∉ l → a.Fresh i → (guard l a).Fresh i
  sat : ∀ m l a, a.WF → (∀ j, j ∉ l → a.Fresh j) → ∀ σ, m.M.sat σ (guard l a) ↔
    ∃ τ, (∀ i ∈ l, project m (τ i) = σ i) ∧ (core m).M.sat τ a
  checker : SIT.Graph.Test
  verify : ∀ m x y, TestAt checker m.M x y ↔
    ∃ p a : (core m).R.Word, project m p.code = x ∧ project m a.code = y ∧
      (core m).stream.accept (labels (core m)) p a

def Derive {P : Type} (A : Form P) :=
  ∃ b, Blocks.Only b ∧ FragCalc.Provable Blocks.noInd (b ++ Blocks.base) A

abbrev Source (A : Fm) := Derive A

theorem Derive.source {A : Fm} : Source A → Blocks.Proves Blocks.S A :=
  fun ⟨_,h,p⟩ => h.proof p

theorem Derive.embed {P : Type} {A : Fm} : Source A → Derive (A.embed : Form P) :=
  fun ⟨_,h,p⟩ => ⟨_,h,FragCalc.embed_proof p⟩

def UniformProof {P : Type} (A : Form P) :=
  ∃ b, Blocks.Only b ∧ FragCalc.Stable Blocks.noInd (b ++ Blocks.base) A

theorem Derive.template {P : Type} {A : Form P} (d : Derive A) (v : Nat) :
    ∃ xs : List Nat, ∀ W : List Nat, (∀ i ∈ xs, i ≠ v → i ∈ W) →
      UniformProof (A.subst (SIT.pass W v)) := by
  obtain ⟨b,h,t⟩ := d
  obtain ⟨xs,g⟩ := FragCalc.stable_template t v
  exact ⟨xs,fun W e => ⟨b,h,g W e⟩⟩

theorem complete_aux {P : Type} [Aux.Index P] {A : Form P} (hw : A.WF)
    (sem : ∀ (m : Outside) (U : P → m.D → Prop) (σ : Val m.D), Aux.sat m.M U σ A) :
    Derive A := by
  apply Blocks.Compact.complete_aux Blocks.base_good (fun _ h => h.wf) hw
  intro D nd M hm _ hi
  obtain ⟨R,rfl,h,l,i⟩ := (Blocks.expansion (M := M)).mp ⟨hm,hi⟩
  exact sem ⟨⟨_,R,h,l⟩,i⟩

theorem equivalent {A : Fm} (hw : A.WF) :
    Source A ↔ ∀ m : Outside, m.M.Valid A := by
  constructor
  · intro p m
    exact Blocks.sound ((Blocks.models_iff m.h m.hl).mpr m.poly) p.source
  intro g
  apply Blocks.Compact.complete Blocks.base_good (fun _ h => h.wf) hw
  intro D nd M h _ g1
  obtain ⟨R,rfl,h,l,i⟩ := (Blocks.expansion (M := M)).mp ⟨h,g1⟩
  exact g ⟨⟨_,R,h,l⟩,i⟩

variable [View] (m : Outside)

abbrev Outside.J (m : Outside) := View.core m
abbrev Outside.v (m : Outside) := View.project m

theorem Outside.inj {a b : m.J.D} : m.v a = m.v b → a=b := View.inject m
theorem Outside.winj {a b : m.J.R.Word} : m.v a.code = m.v b.code → a=b :=
  fun e => FragWord.Word.code_inj m.J.ind (m.inj e)

theorem Outside.num_iff (σ : Val m.D) (i n : Nat) :
    m.M.sat σ (Numeral.num i n) ↔ σ i = m.v (m.J.R.emb n) := by
  rw [m.std.num_iff,View.number]

namespace Ordinary

abbrev checker := View.checker
abbrev boxed := box checker

def Proves (m : World) (a : m.R.Word) :=
  ∃ p, m.stream.accept (labels m) p a

def Linear (A : Fm) (rate : Nat) :=
  ∀ (m : World) (p : m.R.Word),
    m.stream.accept (labels m) p (m.R.word (word A)) →
    ∃ q : m.R.Word, m.O.le (m.O.len q.code) (m.O.mul (m.R.emb rate) (m.O.len p.code)) ∧
      m.stream.accept (labels m) q (m.R.word (word (boxed A)))

theorem sat_provAt (σ : Val m.D) :
    m.M.sat σ (UniformB.provAt checker) ↔
      ∃ b : m.J.R.Word, m.v b.code = σ 0 ∧ Proves m.J b := by
  simp only [UniformB.provAt,Str.sat,Form.eq,Str.atomic,Str.sat_ex,set_self,
    set_other (by decide : 0 ≠ 2),sat_test checker m.M,View.verify m,
    set_other (by decide : 2 ≠ 3)]
  constructor
  · intro test
    obtain ⟨_,w,b,_,hb,hw⟩ := test _ rfl
    exact ⟨b,hb,w,hw⟩
  · rintro ⟨b,hb,w,hw⟩ _ rfl
    exact ⟨m.v w.code,w,b,rfl,hb,hw⟩

end Ordinary
end
end SIT.Sharp.Recast


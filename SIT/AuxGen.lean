import SIT.AuxCtor
import SIT.NameTemplates
import SIT.ModelBlocks
import SIT.LiftGraph

/-!
# A generalization template for the ordinary checker

The first unary letter describes the name. The second describes
the formula. The conclusion uses the exact binary constructor graph
with the universal tag. Its vacuous prefix is added only after the
template variables have been determined.
-/

namespace SIT.AuxGen
open Form Semantics Scan Words Stable
open Param (Model)
open Arithmetic (base)
open OrdinaryH (checker reads labels)
open UniformB (provAt Proves)
open NameTemplates (cert certified prev)
open WordReplay (liftWord)

abbrev F := Form Bool

noncomputable def star (A : F) : F := all 0 (imp A (provAt checker).embed)
noncomputable def raw : F :=
  ex 2 (ex 3 (conj (Aux.ctor .all).embed (conj (hole false 2) (hole true 3))))

noncomputable def generalize (z : Bool) :=
  imp (cert z (hole false)) (imp (star (hole true 0)) (star raw))

theorem raw_wf : raw.WF := ⟨(Aux.wf_embed _).mpr (Aux.ctor_wf _),trivial,trivial⟩

theorem star_wf {A : F} (ha : A.WF) : (star A).WF :=
  ⟨ha,(Aux.wf_embed _).mpr ⟨trivial,checker.wf⟩⟩

theorem sat_star (m : Model) (U : Bool → m.D → Prop) (σ : Val m.D) (A : F) :
    Aux.sat m.M U σ (star A) ↔ ∀ d, Aux.sat m.M U (set σ 0 d) A →
        ∃ b : m.R.Word, b.code = d ∧ Proves labels m b := by
  simp only [star,Aux.sat,Aux.sat_embed,reads.provAt m,set_self]

theorem sat_raw (m : Model) (U : Bool → m.D → Prop) (σ : Val m.D) :
    Aux.sat m.M U σ raw ↔
      ∃ x a : m.R.Word, U false x.code ∧ U true a.code ∧
        (m.R.word [.all] ⋄ x ⋄ a).code = σ 0 := by
  simp only [raw,Aux.sat_ex,Aux.sat_conj,Aux.sat_embed,Aux.sat_ctor m,Aux.sat,set_self,
    set_other (by decide : 0 ≠ 2),set_other (by decide : 0 ≠ 3),
    set_other (by decide : 2 ≠ 3)]
  constructor
  · rintro ⟨_,_,⟨x,a,rfl,rfl,he⟩,hx,ha⟩
    exact ⟨x,a,hx,ha,he⟩
  · rintro ⟨x,a,hx,ha,he⟩
    exact ⟨_,_,⟨x,a,rfl,rfl,he⟩,hx,ha⟩

theorem valid (m : Model) (U : Bool → m.D → Prop) (σ : Val m.D) (z : Bool) :
    Aux.sat m.M U σ (generalize z) := by
  rw [generalize,Aux.sat,NameTemplates.sat_cert m U z σ (p := U false) (fun _ _ => Iff.rfl),
    Aux.sat,sat_star,sat_star]
  intro certX child d hd
  obtain ⟨x,a,hx,ha,he⟩ := (sat_raw m U _).mp hd
  have hn := (NameFormulas.isName_code x).mp (certX.2 _ hx).1
  obtain ⟨b,hb,hpr⟩ := child a.code (by simpa [Aux.sat] using ha)
  cases RingOps.Word.code_inj m.ind hb
  exact ⟨_,he,OrdinaryH.gen hpr hn⟩

theorem provable (z : Bool) : Provable base (generalize z) := by
  apply Aux.complete
  · exact ⟨NameTemplates.cert_wf _ (fun _ => trivial),star_wf trivial,star_wf raw_wf⟩
  · intro D nd M hb hi U σ
    exact valid ⟨D,M,ringOps hb,hi⟩ U σ z

noncomputable def body (W : List Nat) := (fol Bool).prefix W (raw.subst (pass W 0))

noncomputable def prem (W : List Nat) (z : Bool) :=
  [certified W false z,star (prev W true)]

private theorem cert_subst (W : List Nat) (z : Bool) :
    (cert z (hole false)).subst (pass W 0) = certified W false z := by
  cases z <;> simp only [cert,NameTemplates.zeroTest,conj,ex,Form.eq,subst_embed,subst] <;> rfl

private theorem star_subst (A : F) (W : List Nat) :
    (star A).subst (pass W 0) = star (A.subst (pass W 0)) := by
  rw [star,subst,subst,subst_embed]
  rfl

theorem stable (z : Bool) :
    ∃ xs : List Nat, ∀ W, (∀ i ∈ xs, i ≠ 0 → i ∈ W) →
      Stable base (Patterns.chain (prem W z) (star (body W))) := by
  obtain ⟨xs,g⟩ := stable_template (provable z) 0
  refine ⟨xs,?_⟩
  intro W hw
  have h := g W hw
  rw [generalize,subst,cert_subst,subst,star_subst,star_subst] at h
  let M := Stable.modal base Bool
  have un : Stable base (imp (body W) (raw.subst (pass W 0))) := Stable.unwrap _ _
  have finish : Stable base (imp (star (raw.subst (pass W 0))) (star (body W))) :=
    M.allMono (M.pre un (provAt checker).embed) 0
  exact M.chain h (M.post finish (star (prev W true)))

theorem rate (z : Bool) :
    ∃ xs : List Nat, ∀ W, (∀ i ∈ xs, i ≠ 0 → i ∈ W) →
      ∀ C D, ∃ E, Rate C D E (prem W z) (star (body W)) := by
  obtain ⟨xs,g⟩ := stable z
  exact ⟨xs,fun W hw => (g W hw).fits.emit⟩

end SIT.AuxGen

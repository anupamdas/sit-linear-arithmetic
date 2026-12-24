import SIT.AuxCanonical
import SIT.NameTyped
import SIT.Stable

/-!
# Fixed ordinary proof patterns for unary variable certificates

The two auxiliary letters denote arbitrary sets. A certificate says that
a set contains exactly one element, this element is a variable code, and
a fixed flag correctly reports whether it is the code of the first name.
Distinctness is disjointness. These assertions concern codes only.
-/
namespace SIT.NameTemplates
open Form Semantics
open Param (Model)
open NameFormulas (name digit IsName Digit)
open Arithmetic (base)

abbrev F := Form Bool
abbrev Family := Nat → F

noncomputable def zeroTest (z : Bool) : F :=
  if z then (Numeral.num 0 17).embed else (Numeral.num 0 17).embed.neg

noncomputable def cert (z : Bool) (p : Family) : F :=
  conj (ex 0 (p 0)) (all 0 (imp (p 0)
    (conj (name 0).embed (conj (zeroTest z) (all 2 (imp (p 2) (Form.eq 0 2)))))))

def apart (p q : Family) : F := all 0 (imp (p 0) (neg (q 0)))

noncomputable def raw (i b : Bool) : F :=
  ex 2 (conj (digit b 2 0).embed (hole i 2))

def arg (A : F) := (fol Bool).atVar 0 A

def State (m : Model) (z : Bool) (p : m.D → Prop) :=
  (∃ a, p a) ∧ ∀ a, p a →
    IsName m a ∧ (a = m.R.emb 17 ↔ z = true) ∧ ∀ u, p u → a = u

def Next (m : Model) (b : Bool) (p : m.D → Prop) (x : m.D) :=
  ∃ a, Digit m b a x ∧ p a

variable {m : Model} {b c z : Bool} {p q : m.D → Prop}

theorem State.next (h : State m z p) (b : Bool) :
    State m (z && !b) (Next m b p) := by
  obtain ⟨a,ha⟩ := h.1
  obtain ⟨y,hy⟩ := (h.2 a ha).1.total b
  refine ⟨⟨y,a,hy,ha⟩,?_⟩
  rintro x ⟨u,d,hu⟩
  obtain ⟨_,hz,hf⟩ := h.2 u hu
  refine ⟨d.typed,?_,?_⟩
  · have d0 : Digit m false (m.R.emb 17) (m.R.emb 17) := Digit.standard m false 0
    simp only [Bool.and_eq_true,Bool.not_eq_true']
    constructor
    · rintro rfl
      obtain ⟨e,f⟩ := d.injective d0
      exact ⟨hz.mp e,f⟩
    · rintro ⟨e,rfl⟩
      rw [hz.mpr e] at d
      exact d.unique d0
  · rintro w ⟨v,d',hv⟩
    rw [hf v hv] at d
    exact d.unique d'

variable {U : Bool → m.D → Prop} {σ : Val m.D}

theorem cert_wf (z : Bool) {p : Family} (hw : ∀ i, (p i).WF) : (cert z p).WF := by
  have hz : (zeroTest z).WF := by
    cases z <;> exact (Aux.wf_embed _).mpr (Numeral.wf ..)
  exact ⟨hw 0,hw 0,(Aux.wf_embed _).mpr (NameFormulas.name_wf _),hz,hw 2,trivial⟩

theorem raw_wf (i b : Bool) : (raw i b).WF :=
  ⟨(Aux.wf_embed _).mpr (NameFormulas.digit_wf ..),trivial⟩

theorem arg_wf {A : F} (h : A.WF) (i : Nat) : (arg A i).WF := by
  unfold arg Logic.atVar
  split
  · exact h
  · exact ⟨trivial,h⟩

theorem sat_zeroTest (m : Model) (U : Bool → m.D → Prop) (z : Bool) (σ : Val m.D) :
    Aux.sat m.M U σ (zeroTest z) ↔ (σ 0 = m.R.emb 17 ↔ z = true) := by
  cases z <;> simp [zeroTest,Aux.sat,m.R.toStandard.num_iff]

theorem sat_cert (m : Model) (U : Bool → m.D → Prop) (z : Bool) (σ : Val m.D)
    {p : m.D → Prop} {A : Family} (hp : ∀ σ j, Aux.sat m.M U σ (A j) ↔ p (σ j)) :
    Aux.sat m.M U σ (cert z A) ↔ State m z p := by
  simp only [cert,Aux.sat_conj,Aux.sat_ex,Aux.sat,Aux.sat_embed,
    hp,NameFormulas.sat_name m,sat_zeroTest m,Form.eq,Str.atomic,
    set_self,set_other (by decide : 0 ≠ 2)]
  rfl

theorem sat_apart (m : Model) (U : Bool → m.D → Prop) (σ : Val m.D)
    {p q : m.D → Prop} {A B : Family} (hp : ∀ σ j, Aux.sat m.M U σ (A j) ↔ p (σ j))
    (hq : ∀ σ j, Aux.sat m.M U σ (B j) ↔ q (σ j)) :
    Aux.sat m.M U σ (apart A B) ↔ ∀ x, p x → ¬q x := by
  simp only [apart,Aux.sat,hp,hq,set_self]

theorem sat_raw (m : Model) (U : Bool → m.D → Prop) (i b : Bool) (σ : Val m.D) :
    Aux.sat m.M U σ (raw i b) ↔ Next m b (U i) (σ 0) := by
  simp only [raw,Aux.sat_ex,Aux.sat_conj,Aux.sat,Aux.sat_embed,
    NameFormulas.sat_digit m,set_self,set_other (by decide : 0 ≠ 2)]
  rfl

theorem sat_arg (m : Model) (U : Bool → m.D → Prop) (i b : Bool) (σ : Val m.D) (t : Nat) :
    Aux.sat m.M U σ (arg (raw i b) t) ↔ Next m b (U i) (σ t) := by
  unfold arg Logic.atVar
  split
  · next e => rw [e]; exact sat_raw m U i b σ
  · next e => simp [fol,Aux.sat,Str.atomic,Form.eq,e,sat_raw m]

private theorem letter (m : Model) (U : Bool → m.D → Prop) (i : Bool) (σ : Val m.D) (t : Nat) :
    Aux.sat m.M U σ (hole i t) ↔ U i (σ t) := Iff.rfl

end SIT.NameTemplates

namespace SIT.NameTemplates
open Form Semantics
open Param (Model)
open Arithmetic (base)

private theorem prove {A : F} (hw : A.WF)
    (h : ∀ (m : Model) (U : Bool → m.D → Prop) (σ : Val m.D), Aux.sat m.M U σ A) :
    Provable base A := by
  refine Aux.complete hw ?_
  intro D nd M hb hi
  exact h ⟨D,M,ringOps hb,hi⟩

noncomputable def advance (z b : Bool) :=
  imp (cert z (hole false)) (cert (z && !b) (arg (raw false b)))

noncomputable def unequal (b c : Bool) :=
  apart (arg (raw false b)) (arg (raw true c))

def differing := apart (hole false) (hole true)

noncomputable def opposite (z : Bool) :=
  imp (cert z (hole false)) (imp (cert (!z) (hole true)) differing)

theorem prove_advance (z b : Bool) : Provable base (advance z b) := by
  refine prove ⟨cert_wf _ (fun _ => trivial),cert_wf _ (arg_wf (raw_wf ..))⟩ ?_
  intro m U σ
  rw [advance,Aux.sat,sat_cert m U _ σ (letter m U false),
    sat_cert m U _ σ (sat_arg m U false b)]
  exact fun h => h.next b

theorem prove_opposite (z : Bool) : Provable base (opposite z) := by
  refine prove ⟨cert_wf _ (fun _ => trivial),cert_wf _ (fun _ => trivial),trivial,trivial⟩ ?_
  intro m U σ
  rw [opposite,Aux.sat,sat_cert m U _ σ (letter m U false),Aux.sat,
    sat_cert m U _ σ (letter m U true),differing,sat_apart m U σ (letter m U false)
    (letter m U true)]
  intro p q a ha hb
  have he := (p.2 a ha).2.1.symm.trans (q.2 a hb).2.1
  cases z <;> simp at he

theorem prove_last {b c : Bool} (hbc : b ≠ c) : Provable base (unequal b c) := by
  refine prove ⟨arg_wf (raw_wf ..) _,arg_wf (raw_wf ..) _⟩ ?_
  intro m U σ
  rw [unequal,sat_apart m U σ (sat_arg m U false b) (sat_arg m U true c)]
  rintro a ⟨x,d,_⟩ ⟨y,e,_⟩
  exact hbc (d.injective e).2

theorem prove_equal (b : Bool) : Provable base (imp differing (unequal b b)) := by
  refine prove ⟨⟨trivial,trivial⟩,arg_wf (raw_wf ..) _,arg_wf (raw_wf ..) _⟩ ?_
  intro m U σ
  rw [Aux.sat,differing,sat_apart m U σ (letter m U false) (letter m U true),
    unequal,sat_apart m U σ (sat_arg m U false b) (sat_arg m U true b)]
  rintro h a ⟨x,d,p⟩ ⟨y,e,q⟩
  exact h x p ((d.injective e).1.symm ▸ q)

end SIT.NameTemplates

namespace SIT.NameTemplates
open Form
open Arithmetic (base)

private theorem embed_fresh {A : Fm} {x : Nat} (h : A.Fresh x) :
    (A.embed : F).Fresh x := by
  unfold embed
  induction A with
  | atom => exact h
  | hole i _ => cases i
  | neg _ ih => exact ih h
  | iff _ _ ia ib | imp _ _ ia ib => exact ⟨ia h.1,ib h.2⟩
  | all _ _ ih => exact Or.imp_right ih h
  | bd _ _ _ ih => exact ⟨h.1,Or.imp_right ih h.2⟩

theorem raw_fresh {x : Nat} (hx : x ≠ 0) (i b : Bool) : (raw i b).Fresh x := by
  by_cases h : x = 2
  · exact Or.inl h
  exact Or.inr ⟨embed_fresh (NameFormulas.digit_fresh _ h hx),h⟩

def prev (W : List Nat) (i : Bool) := (fol Bool).prefix W (hole i 0)

noncomputable def body (W : List Nat) (i b : Bool) :=
  (fol Bool).prefix W ((raw i b).subst (pass W 0))

noncomputable def certified (W : List Nat) (i z : Bool) :=
  cert z (arg (prev W i))

noncomputable def advanced (W : List Nat) (z b : Bool) :=
  cert (z && !b) (arg (body W false b))

noncomputable def disjoint (W : List Nat) (b c : Bool) :=
  apart (arg (body W false b)) (arg (body W true c))

def different (W : List Nat) :=
  apart (arg (prev W false)) (arg (prev W true))

private theorem cert_subst (W : List Nat) (z : Bool) (A : Family) :
    (cert z A).subst (pass W 0) =
      cert z (fun i => (A i).subst (pass W 0)) := by
  cases z <;> simp [cert,zeroTest,conj,ex,Form.eq,subst]

private theorem cert_subst_arg (W : List Nat) (z : Bool) (A : F) :
    (cert z (arg A)).subst (pass W 0) =
      cert z (arg (A.subst (pass W 0))) := by
  rw [cert_subst]
  rfl

private theorem cert_inner (z : Bool) (g : Bool → Family) :
    (cert z (hole false)).subst g = cert z (g false) := by
  cases z <;> simp [cert,zeroTest,conj,ex,Form.eq,subst]

private theorem cert_rewrap {W : List Nat} (hw : 0 ∉ W) (z b : Bool) :
    Stable base (imp (cert (z && !b) (arg ((raw false b).subst (pass W 0))))
      (advanced W z b)) := by
  have h := Stable.rewrap_context (b := base) (W := W) 0 (cert (z && !b) (hole false))
    (cert_wf _ (fun _ => trivial)) (fun _ => raw false b) (fun _ => raw_wf _ _)
    (fun _ x hx => raw_fresh (fun e => hw (e ▸ hx)) _ _)
  rw [cert_inner,cert_inner] at h
  exact (Stable.modal base Bool).eqv_fwd h

private theorem apart_rewrap {W : List Nat} (hw : 0 ∉ W) (b c : Bool) :
    Stable base (imp ((unequal b c).subst (pass W 0)) (disjoint W b c)) := by
  have h := Stable.rewrap_context (b := base) (W := W) 0 differing
    ⟨trivial,trivial⟩ (fun i => raw i (if i then c else b)) (fun _ => raw_wf _ _)
    (fun _ x hx => raw_fresh (fun e => hw (e ▸ hx)) _ _)
  exact (Stable.modal base Bool).eqv_fwd h

theorem advance_stable (z b : Bool) :
    ∃ xs : List Nat, ∀ W, 0 ∉ W → (∀ i ∈ xs, i ≠ 0 → i ∈ W) →
      Stable base (imp (certified W false z) (advanced W z b)) := by
  obtain ⟨xs,h⟩ := stable_template (prove_advance z b) 0
  refine ⟨xs,?_⟩
  intro W hW hxs
  have g := h W hxs
  rw [advance,subst,cert_subst_arg,cert_subst] at g
  exact (Stable.core base Bool).chain g (cert_rewrap hW z b)

theorem opposite_stable (z : Bool) :
    ∃ xs : List Nat, ∀ W, 0 ∉ W → (∀ i ∈ xs, i ≠ 0 → i ∈ W) →
      Stable base (imp (certified W false z) (imp (certified W true (!z)) (different W))) := by
  obtain ⟨xs,h⟩ := stable_template (prove_opposite z) 0
  refine ⟨xs,?_⟩
  intro W _ hxs
  have g := h W hxs
  rw [opposite,subst,subst,cert_subst,cert_subst] at g
  exact g

theorem last_stable {b c : Bool} (hbc : b ≠ c) :
    ∃ xs : List Nat, ∀ W, 0 ∉ W → (∀ i ∈ xs, i ≠ 0 → i ∈ W) →
      Stable base (disjoint W b c) := by
  obtain ⟨xs,h⟩ := stable_template (prove_last hbc) 0
  exact ⟨xs,fun W hw hxs => (apart_rewrap hw b c).mp (h W hxs)⟩

theorem equal_stable (b : Bool) :
    ∃ xs : List Nat, ∀ W, 0 ∉ W → (∀ i ∈ xs, i ≠ 0 → i ∈ W) →
      Stable base (imp (different W) (disjoint W b b)) := by
  obtain ⟨xs,h⟩ := stable_template (prove_equal b) 0
  exact ⟨xs,fun W hw hxs => (Stable.core base Bool).chain (h W hxs) (apart_rewrap hw b b)⟩

end SIT.NameTemplates

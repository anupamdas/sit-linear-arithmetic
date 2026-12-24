import SIT.ModelBalance
import SIT.LocalFrame

/-!
# First decrease from a bounded test

A cap may be chosen separately for each word if the test works
simultaneously on all its prefixes at that cap. Only bounded induction
on the scale of the candidate prefix is used.
-/

namespace SIT.Scan.Weight
open Semantics UniformB
open Param (Model Ctx WFun Fun)

private def env (m : Model) (w : m.R.Word) (n : m.D) : Val m.D :=
  set (Local.vals m w w) 10 n

private def frame : Ctx where
  X m := m.R.Word × m.D × m.D
  names := List.range 11
  sat m σ x := ∀ i ∈ List.range 11, σ i = set (env m x.1 x.2.1) 0 x.2.2 i
  localize h e := fun i hi => (e i hi).trans (h i hi)

private theorem frame.k : Constants frame :=
  ⟨⟨2,by decide,by decide,fun _ _ _ h => h 2 (by decide)⟩,
   ⟨3,by decide,by decide,fun _ _ _ h => h 3 (by decide)⟩,
   ⟨4,by decide,by decide,fun _ _ _ h => h 4 (by decide)⟩,
   ⟨5,by decide,by decide,fun _ _ _ h => h 5 (by decide)⟩,
   ⟨6,by decide,by decide,fun _ _ _ h => h 6 (by decide)⟩,
   ⟨7,by decide,by decide,fun _ _ _ h => h 7 (by decide)⟩⟩

private theorem frame.input : WNum frame (fun _ x => x.1) :=
  ⟨⟨8,by decide,by decide,fun _ _ _ h => h 8 (by decide)⟩,
   ⟨9,by decide,by decide,fun _ _ _ h => h 9 (by decide)⟩⟩

private theorem frame.cap : Num frame (fun _ x => x.2.1) :=
  ⟨10,by decide,by decide,fun _ _ _ h => h 10 (by decide)⟩

private theorem frame.index : Num frame (fun _ x => x.2.2) :=
  ⟨0,by decide,by decide,fun _ _ _ h => h 0 (by decide)⟩

variable {m : Model} {W : Weight m} {P : ∀ s : Model, s.D → s.R.Word → Prop}

def DropDef (P : ∀ s : Model, s.D → s.R.Word → Prop) :=
  ∀ {Γ : Ctx} {n : Fun Γ} {x : WFun Γ}, Constants Γ → Num Γ n → WNum Γ x →
    Pred Γ (fun s i => P s (n s i) (x s i))

private theorem place (h : DropDef P) :
    Pred frame (fun s i => ∃ p u, i.1 = p ⋄ u ∧
      p.scale = i.2.2 ∧ P s i.2.1 p) := by
  apply frame.input.cut frame.k
  intro Γ ρ e p u hp _
  exact (hp.scale.eq (frame.index.lift e)).and (h (frame.k.lift e) (frame.cap.lift e) hp)

theorem minimum (h : DropDef P)
    (correct : ∀ w, (m.R.stream m.ind).clean w → ∃ n, ∀ p, Pref p w →
      (P m n p ↔ m.R.LT (W.pos p) (W.neg p))) : W.Minimum := by
  intro w hw neg
  obtain ⟨n,hn⟩ := correct w hw
  obtain ⟨A,b,f,_,ho⟩ := place h
  let Q := fun z : m.D => ∃ p u, w = p ⋄ u ∧ p.scale = z ∧ P m n p
  have defQ : ∀ z, m.M.sat (set (env m w n) 0 z) A ↔ Q z :=
    fun z => ho _ _ (w,n,z) (fun _ _ => rfl)
  have wit : Q w.scale :=
    ⟨w,_,(rightId _).symm,rfl,(hn _ (Pref.refl w)).mpr neg⟩
  obtain ⟨_,⟨p,u,he,rfl,hp⟩,lo⟩ := m.R.least_witness m.ind _ A b f defQ ⟨_,wit⟩
  refine ⟨p,⟨u,he⟩,(hn _ ⟨u,he⟩).mp hp,?_⟩
  rintro q ⟨v,hv⟩ hq
  exact lo _ ⟨q,v,hv,rfl,(hn _ ⟨v,hv⟩).mpr hq⟩

end SIT.Scan.Weight

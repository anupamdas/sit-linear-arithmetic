import SIT.SharpCount
import SIT.SharpUniform

/-! # Prefix-count certificates for fixed arithmetic tests

Every reading in a certificate is capped at the queried index.
This also makes validation a bounded formula for arbitrary tapes.
-/
namespace SIT.Sharp.Census
open FragBuss FragDef Semantics Blocks

abbrev Kind := ∀ m : World, m.D → m.D → Prop

structure Test (F : Kind) : Prop where
  sharp : ∀ {m : World} {Γ : Ctx m.D} {x i : Fn Γ},
    Num m.O Γ x → Num m.O Γ i → Pred m.O Γ (fun y => F m (x y) (i y))
  uniform : ∀ {Γ : Uniform.Ctx} {x i : Uniform.Fn Γ}, Uniform.Num Γ x →
    Uniform.Num Γ i → Uniform.Pred Γ (fun m y => F m (x m y) (i m y))

def At (R : Ops D) (C : D → D → Prop) (s c : D) := R.le c s ∧ C s c

def Stamped (m : World) (F : Kind) (raw z b r t w : m.D) : m.D → m.D → Prop :=
  At m.O (Reader m.O z b r t w (F m raw))

def Reports (m : World) (F : Kind) (raw n z c : m.D) : Prop :=
  ∃ b, m.O.le b (m.O.len z) ∧ ∃ r, m.O.le r (m.O.len z) ∧
  ∃ t, m.O.le t (m.O.len z) ∧ ∃ w, m.O.le w (limit m.h z) ∧
    PrefixLaw m.O n (F m raw) (Stamped m F raw z b r t w) ∧ Stamped m F raw z b r t w n c

noncomputable def count {m : World} (F : Kind) (raw n : m.D) : m.D := by
  classical
  exact if a : ∃ c z, Reports m F raw n z c then a.choose else m.O.zero

variable {m : World} {F : Kind} {n raw z : m.D}

theorem Test.total (h : Test F) (raw : m.D) (hn : m.O.le n (m.O.len z)) (nz : m.O.len z ≠ m.O.zero) :
    ∃ c, Reports m F raw n z c := by
  have sat : (base m.D).sat (fun _ => m.O.zero) () := trivial
  have hx := Ctx.assign (Ctx.assign sat raw) z
  let Γ := (base m.D).push.push
  let P : Γ.X → m.D → Prop := fun y => F m y.1.2
  have hp : TestDef m.O Γ P :=
    fun {_ _} e {_} hi => h.sharp (((Num.last m.O (base m.D)).lift (base m.D).push.ext).lift e) hi
  obtain ⟨b,hb,r,hr,t,ht,w,hw,u⟩ := compressedCount (P := P) m.h hx
    (Num.last m.O (base m.D).push) hp hn nz
  have a : PrefixLaw m.O n (F m raw) (Stamped m F raw z b r t w) :=
    u.congr m.h (fun _ _ => Iff.rfl) (fun _ hs _ =>
      ⟨fun e => ⟨u.bound hs e,e⟩,And.right⟩)
  obtain ⟨c,hc⟩ := a.total _ (m.h.discrete.refl _)
  exact ⟨c,b,hb,r,hr,t,ht,w,hw,a,hc⟩

theorem Test.chosen (h : Test F) (raw : m.D) (hn : m.O.le n (m.O.len z)) :
    ∃ a, Reports m F raw n a (count (m:=m) F raw n) := by
  have le : m.O.le n (m.O.len (m.O.succ (m.O.add z z))) := by
    rw [m.h.len_odd]
    exact m.h.discrete.trans hn (le_add m.h _ _)
  have ne : m.O.len (m.O.succ (m.O.add z z)) ≠ m.O.zero :=
    mt (len_zero_iff m.h _).mp (m.h.discrete.succ_ne_zero _)
  obtain ⟨c,hc⟩ := h.total raw le ne
  have a : ∃ c z, Reports m F raw n z c := ⟨_,_,hc⟩
  rw [count,dif_pos a]
  exact a.choose_spec
end SIT.Sharp.Census

import Bridge.DataRead
import Bridge.NameCost
import SIT.SharpBandRun

/-!
# Requests for name certificates

The permitted length includes one additional variable token. This
allows a fixed default pair even if a sorted slot has an empty key.
-/
namespace SIT.Sharp.Recast.Names
variable [View]
open FragDef Semantics Build
noncomputable section
variable {m : World} {Γ Δ : Ctx m.D} {p B q v : m.R.Word}
  {d : Nat} {W : List Nat} {u : Data p d W}

abbrev Request (m : World) := m.R.Word × m.R.Word

structure ReadyRequest (B : m.R.Word) (r : Request m) : Prop where
  left : r.1.isName
  right : r.2.isName
  leftSize : m.O.le (m.h.size r.1) (m.O.succ (m.h.size B))
  rightSize : m.O.le (m.h.size r.2) (m.O.succ (m.h.size B))

structure Asked (B : m.R.Word) (H : Request m → Prop) : Prop where
  total : ∃ r, H r
  single : ∀ {r s}, H r → H s → r = s
  ready : ∀ {r}, H r → ReadyRequest B r

structure Answered (u : Data p d W) (r : Request m) (q : m.R.Word) : Prop where
  left : ∀ {x}, u.name r.1 x → m.stream.member q (certificate (truth (r.1 = m.R.word [.v])) x)
  right : ∀ {y}, u.name r.2 y → m.stream.member q (certificate (truth (r.2 = m.R.word [.v])) y)
  apart : ∀ {x y}, u.name r.1 x → u.name r.2 y → r.1 ≠ r.2 → m.stream.member q (separated x y)

def Reader (m : World) (Γ : Ctx m.D) (H : Γ.X → Request m → Prop) :=
  ∀ {Δ : Ctx m.D} {f : Δ.X → Γ.X}, Ext Δ Γ f →
    ∀ {F : Δ.X → Request m → Prop},
      (∀ {Θ : Ctx m.D} {g : Θ.X → Δ.X}, Ext Θ Δ g →
        ∀ {x y : WFn m.h Θ}, WordDef m Θ x → WordDef m Θ y →
          Pred m.O Θ (fun t => F (g t) (x t,y t))) →
      Pred m.O Δ (fun t => ∃ r, H (f t) r ∧ F t r)

omit [View] in
theorem Reader.lift {H : Γ.X → Request m → Prop} (h : Reader m Γ H)
    {f : Δ.X → Γ.X} (e : Ext Δ Γ f) : Reader m Δ (fun t => H (f t)) :=
  fun {_ _} g => h (e.comp g)

omit [View] in
theorem Reader.pair {x y : WFn m.h Γ} (hx : WordDef m Γ x) (hy : WordDef m Γ y) :
    Reader m Γ (fun t r => r = (x t,y t)) := by
  intro Δ f e F hF
  let l : Ext Δ Δ id := ⟨Nat.le_refl _,fun h => h⟩
  exact (hF l (hx.lift e) (hy.lift e)).congr (fun _ => by simp)

omit [View] in
theorem ReadyRequest.default (B : m.R.Word) :
    ReadyRequest B (m.R.word [.v],m.R.word [.v]) := by
  have h := Sharp.Names.Index.zero m
  have e : m.O.le (m.h.size (m.R.word [.v])) (m.O.succ (m.h.size B)) := by
    rw [h.size]
    exact add_r m.h (m.h.discrete.least _) _
  exact ⟨h.1,h.1,e,e⟩

theorem Answered.extend {r : Request m} (h : Answered u r q) (e : Pref q v) :
    Answered u r v := by
  obtain ⟨w,rfl⟩ := e
  exact ⟨fun {_} x => m.stream.member_left (h.left x),
    fun {_} y => m.stream.member_left (h.right y),
    fun {_ _} x y g => m.stream.member_left (h.apart x y g)⟩

end
end SIT.Sharp.Recast.Names

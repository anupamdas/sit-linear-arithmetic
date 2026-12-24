import Bridge.CertTape
import SIT.SharpBands

/-! # Reading the unique literal key of a sorted certificate record -/
namespace SIT.Sharp.Recast.CertTape
variable [View]
open FragDef Semantics FragLengthGraph Slots Build
noncomputable section
variable {m : World} {p B : m.R.Word} {Γ : Ctx m.D} {d : Nat}
    {W : List Nat} {u : Data p d W} {i s t : m.D}

abbrev KeyScript (m : World) := m.R.Word → m.D → m.D → Padded.Script m

def eachRow (u : Data p d W) (K : KeyScript m) : Rows m :=
  fun s t l r v => ∃ i B, slots p d i B ∧ At p d u.z u.t i (m.h.size B) s t ∧ K B s t l r v

theorem eachRow_eq (u : Data p d W) (K : KeyScript m)
    (key : slots p d i B) (atSlot : At p d u.z u.t i (m.h.size B) s t) :
    eachRow u K s t = K B s t := by
  funext l r v
  apply propext
  constructor
  · rintro ⟨j,A,k,h,v⟩
    cases Slots.word_unique (Key := slots p d) (fun {_ _ _} => Key.single) u.sorted
      key k atSlot.2.2 h.2.2
    exact v
  · exact fun h => ⟨i,B,key,atSlot,h⟩

theorem eachRow_room (u : Data p d W) (K : KeyScript m) (k : Nat)
    (h : ∀ B s t i, slots p d i B → At p d u.z u.t i (m.h.size B) s t →
      Padded.Band m (m.O.mul (m.R.emb k) s) (m.O.mul (m.R.emb k) (m.O.succ t)) (K B s t)) :
    Room u k (eachRow u K) := by
  intro i n s t slot
  obtain ⟨B,key,rfl⟩ := slot.1
  rw [eachRow_eq u K key slot]
  exact ⟨(h _ _ _ _ key slot).layout,(h _ _ _ _ key slot).after⟩

theorem eachRow_reader (hr : u.Readers Γ) (K : KeyScript m)
    (h : ∀ {Δ : Ctx m.D}, u.Readers Δ → ∀ {B : WFn m.h Δ} {s t : Fn Δ},
      Counted m Δ B → Num m.O Δ s → Num m.O Δ t →
      Padded.Dynamic m Δ (fun y => K (B y) (s y) (t y))) :
    Reader u Γ (eachRow u K) := by
  intro Δ _ e i _ s t hi _ hs ht atSlot F hf
  refine ((hr.input.lift e).factor (P := fun y B =>
    slots p d (i y) B ∧ ∃ l r v, K B (s y) (t y) l r v ∧ F y l r v) ?_).congr ?_
  · intro Θ _ g B hb
    have rd := hr.lift (e.comp g)
    apply (slots_def d rd.input (hi.lift g) hb.toWordDef).and
    let self : Ext Θ Θ id := ⟨Nat.le_refl _,fun h => h⟩
    apply h rd hb (hs.lift g) (ht.lift g) self
    intro Ξ _ j _ _ _ hl hr hv
    exact hf (g.comp j) hl hr hv
  · intro y
    have z := atSlot y
    obtain ⟨B,key,len⟩ := z.1
    rw [← len] at z
    rw [eachRow_eq u K key z]
    constructor
    · rintro ⟨A,_,ha,f⟩
      cases Key.single key ha
      exact f
    · intro f
      exact ⟨B,Mark.base_inside ((represented (d:=order d) (q:=p) (b:=B)).mp ⟨_,key⟩),key,f⟩

end
end SIT.Sharp.Recast.CertTape

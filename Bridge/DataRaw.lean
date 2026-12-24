import Bridge.DataForm

/-! # Sharp access to the raw bodies used by substitution templates -/
namespace SIT.Sharp.Recast.Build
variable [View]
open FragDef FragLengthGraph
open Recast.Names (Valid wrappedWord)
noncomputable section
variable {m : World} {Γ : Ctx m.D} {N : Γ.X → Map m} {W : List Nat}

omit [View] in
theorem Binds.raw (h : Binds m Γ N) (W : List Nat) :
    Binds m Γ (fun y a v => N y a (wrappedWord W v)) := by
  intro Δ r e a ha G hG
  let hds := m.R.word (QNames.headers W)
  refine (h e ha (G:=fun y b => ∃ x v, b = x ⋄ v ∧ x = hds ∧ G y v) ?_).congr ?_
  · intro Θ s f b hb
    apply hb.cut
    intro Ξ t g x v hx hv
    exact (hx.eq (WordDef.word m Ξ (QNames.headers W))).and (hG (f.comp g) hv)
  · intro y
    constructor
    · rintro ⟨_,h,_,v,rfl,rfl,g⟩
      exact ⟨v,h,g⟩
    · rintro ⟨v,h,g⟩
      exact ⟨_,h,hds,v,rfl,rfl,g⟩

namespace Data
variable {p a b : m.R.Word} {d : Nat} (u : Data p d W)

def raw (a : m.R.Word) : m.R.Word := by
  classical
  exact if h : ∃ y, u.get a (wrappedWord W y) then h.choose else m.stream.empty

theorem raw_eq (h : u.get a (wrappedWord W b)) : u.raw a = b := by
  classical
  have yes : ∃ v, u.get a (wrappedWord W v) := ⟨b,h⟩
  rw [raw,dif_pos yes]
  exact m.stream.leftCancel (u.single yes.choose_spec h)

theorem raw_get (h : Mark.retained lengthF p d a) : u.get a (wrappedWord W (u.raw a)) := by
  obtain ⟨y,e,_⟩ := u.unwrap (u.term_get h)
  have g := u.term_get h
  rw [e] at g
  rwa [u.raw_eq g]

theorem raw_valid (h : Mark.retained lengthF p d a) : Valid (u.raw a) := by
  obtain ⟨y,e,f⟩ := u.unwrap (u.raw_get h)
  rw [show u.raw a = y from m.stream.leftCancel e]
  exact f

theorem term_wrap (h : Mark.retained lengthF p d a) : u.term a = wrappedWord W (u.raw a) :=
  u.term_eq (u.raw_get h)

theorem raw_size (h : Mark.retained lengthF p d a) :
    m.O.le (m.h.size (u.raw a)) (m.O.mul (m.R.emb (rate W)) (m.h.size a)) := by
  refine m.R.trans ?_ (u.linear (u.raw_get h))
  rw [wrappedWord,size_cat]
  exact m.R.le_add_left ..

theorem read_raw (hg : Binds m Γ (fun _ => u.get))
    {v : WFn m.h Γ} (hv : WordDef m Γ v)
    (h : ∀ y, Mark.retained lengthF p d (v y))
    {P : Γ.X → m.R.Word → Prop} (hP : OnWords m Γ P) :
    Pred m.O Γ (fun y => P y (u.raw (v y))) := by
  let e : Ext Γ Γ id := ⟨Nat.le_refl _,fun h => h⟩
  refine (hg.raw W e hv (G := P) hP).congr ?_
  intro y
  exact ⟨fun ⟨b,hb,g⟩ => (u.raw_eq hb).symm ▸ g,fun g => ⟨_,u.raw_get (h y),g⟩⟩

end Data
end
end SIT.Sharp.Recast.Build

import Bridge.BindProjected

/-! # A sharp binder and linear slot for the guarded-name projections -/
namespace SIT.Sharp.Recast.Node.Bind
variable [View]
open FragDef Words Build Names FragLengthGraph
open Projection (Tool)
noncomputable section
variable {m : World} {Γ : Ctx m.D} {B p w : m.R.Word}
    {j d : Nat} {W : List Nat} {u : Data p d W} {A : WFn m.h Γ}
    {P₀ : Tool W} {js : List Nat} {F : Γ.X → m.R.Word → Prop}

theorem Piece.defn (P₀ : Tool W) (hr : u.Readers Γ) (hb : Counted m Γ A)
    (j : Nat) (hF : Build.OnWords m Γ F) :
    Pred m.O Γ (fun y => ∃ w, Piece P₀ u (A y) j w ∧ F y w) := by
  have left : Pred m.O Γ (fun y => ∃ x z, Need (A y) j x z ∧
      ∃ v, u.name x (wrappedWord W v) ∧ F y (P₀.project x v)) := by
    apply Need.bind hb
    intro Δ r e x z hx _
    apply Binds.raw (N:=fun _ => u.name) hr.name W e hx
      (G:=fun y v => F (r y) (P₀.project (x y) v))
    intro Θ s g v hv
    exact P₀.project_bind (hx.lift g) hv
      (G:=fun y w => F (r (s y)) w) (fun {_} hw => hF (e.comp g) hw)
  have yes := Need.bind hb j (Q:=fun _ x _ => x=x) (fun {_ _} _ {_ _} h _ => h.eq h)
  have self : Ext Γ Γ id := ⟨Nat.le_refl _,fun h => h⟩
  refine (left.or (yes.neg.and (hF self (WordDef.empty m Γ)))).congr ?_
  intro y
  simp only [and_true]
  constructor
  · rintro (⟨x,z,g,v,a,h⟩|⟨no,h⟩)
    · exact ⟨_,.inl ⟨x,z,g,v,a,rfl⟩,h⟩
    exact ⟨_,.inr ⟨no,rfl⟩,h⟩
  · rintro ⟨_,⟨x,z,g,v,a,rfl⟩|⟨no,rfl⟩,h⟩
    · exact .inl ⟨x,z,g,v,a,h⟩
    exact .inr ⟨no,h⟩

theorem Pieces.defn (P₀ : Tool W) (hr : u.Readers Γ) (hb : Counted m Γ A)
    (js : List Nat) (hF : Build.OnWords m Γ F) :
    Pred m.O Γ (fun y => ∃ w, Pieces P₀ u (A y) js w ∧ F y w) := by
  induction js generalizing Γ with
  | nil =>
    have self : Ext Γ Γ id := ⟨Nat.le_refl _,fun h => h⟩
    exact (hF self (WordDef.empty m Γ)).congr (fun _ => by simp [Pieces])
  | cons j js ih =>
    refine (Piece.defn P₀ hr hb j (F:=fun y a => ∃ b, Pieces P₀ u (A y) js b ∧
      F y (a ⋄ b)) ?_).congr ?_
    · intro Δ r e a ha
      apply ih (hr.lift e) (hb.lift e) (F:=fun y b => F (r y) (a y ⋄ b))
      intro Θ s g b hb
      exact hF (e.comp g) ((ha.lift g).cat hb)
    · intro y
      exact ⟨fun ⟨a,h,b,k,f⟩ => ⟨_,⟨a,b,h,k,rfl⟩,f⟩,
        fun ⟨_,⟨a,b,h,k,rfl⟩,f⟩ => ⟨a,h,b,k,f⟩⟩

theorem Project.defn (P₀ : Tool W) (hr : u.Readers Γ) (hb : Counted m Γ A)
    (hF : Build.OnWords m Γ F) :
    Pred m.O Γ (fun y => ∃ w, Project P₀ u (A y) w ∧ F y w) :=
  Pieces.defn P₀ hr hb _ (F:=F) hF

theorem Piece.bound (h : Piece P₀ u B j w) :
    m.O.le (m.h.size w) (Padded.width P₀.rate B) := by
  rcases h with ⟨x,_,need,v,name,rfl⟩|⟨_,rfl⟩
  · exact m.R.trans (P₀.project_fits name) (mul_l m.h _ (add_r m.h need.small _))
  rw [size_empty]
  exact m.R.least _

def cost (P₀ : Tool W) : List Nat → Nat
  | [] => 0
  | _::js => P₀.rate + cost P₀ js

theorem Pieces.bound (h : Pieces P₀ u B js w) :
    m.O.le (m.h.size w) (Padded.width (cost P₀ js) B) := by
  induction js generalizing w with
  | nil =>
    rw [show w=m.stream.empty from h,size_empty]
    exact m.R.least _
  | cons j js ih =>
    obtain ⟨a,b,h,g,rfl⟩ := h
    rw [size_cat,Padded.width,cost,← m.R.add_emb,← m.h.mul_eq,m.R.add_mul,m.h.mul_eq,m.h.mul_eq]
    exact m.R.add_le_add h.bound (ih g)

def projectRate (P₀ : Tool W) := cost P₀ [0,1,2]

theorem Project.bound (h : Project P₀ u B w) :
    m.O.le (m.h.size w) (Padded.width (projectRate P₀) B) :=
  Pieces.bound h

end
end SIT.Sharp.Recast.Node.Bind

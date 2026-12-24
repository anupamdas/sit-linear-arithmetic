import Bridge.CertProject

/-!
# Sharp recognition and length bound of the local projection row

Three fixed operand positions suffice, including any padding.
All comparisons in a block are against the four distinguished
names, and the bound is charged only to the printed source word.
-/
namespace SIT.Sharp.Recast.CertTape.Local
variable [View]
open FragDef Words
open Node.Plain (J)
open Node.Projection (Tool)
open Node.Projection.Tool (Read known)
noncomputable section
variable {m : World} {p B w : m.R.Word} {d : Nat} {W : List Nat}
    {u : Build.Data p d W} {t : Tok} {j : J} {a f : Triple m} {P : Tool W}
    {Γ : Ctx m.D} {X Y : Γ.X → Triple m} {A : WFn m.h Γ}
    {F : Γ.X → m.R.Word → Prop}

theorem piece_def (P : Tool W) (t : Tok) (j : J)
    (hx : ∀ i, Counted m Γ (fun y => X y i)) (hy : ∀ i, WordDef m Γ (fun y => Y y i)) :
    Read m Γ (fun y => piece P t (X y) (Y y) j) := by
  unfold piece
  cases kind t j
  · exact fun {_} h => P.project_bind (hx j).toWordDef (hy j) h
  · exact known (.empty m Γ)

theorem Projects.defn (P : Tool W) (hr : u.Readers Γ) (hb : Counted m Γ A)
    (hF : Build.OnWords m Γ F) :
    Pred m.O Γ (fun y => ∃ w, Projects P u (A y) w ∧ F y w) := by
  have none := Args.bind hr hb (F := fun _ _ x _ => x 0 = x 0)
    (fun _ _ {_ _} _ {_ _} hx _ => (hx 0).toWordDef.eq (hx 0).toWordDef)
  let e : Ext Γ Γ id := ⟨Nat.le_refl _,fun h => h⟩
  refine ((Args.bind hr hb (F := fun y t x f => F y (group P t x f)) ?_).or
    (none.neg.and (hF e (WordDef.empty m Γ)))).congr ?_
  · intro t _ Δ r g a f ha hf
    have h := fun i => piece_def (X := a) (Y := f) P t i ha hf
    exact ((h 0).cat ((h 1).cat (h 2))) (G := fun y => F (r y)) (fun hv => hF g hv)
  · intro y
    simp only [and_true]
    constructor
    · rintro (⟨t,x,f,g,l⟩|⟨n,l⟩)
      · exact ⟨_,.inl ⟨t,x,f,g,rfl⟩,l⟩
      exact ⟨_,.inr ⟨n,rfl⟩,l⟩
    · rintro ⟨_,⟨t,x,f,g,rfl⟩|⟨n,rfl⟩,l⟩
      · exact .inl ⟨t,x,f,g,l⟩
      exact .inr ⟨n,l⟩

def projectRate (P : Tool W) := P.rate + (P.rate + P.rate)

theorem Args.piece_bound (P : Tool W) (h : Args u B t a f) (j : J) :
    m.O.le (m.h.size (piece P t a f j)) (Padded.width P.rate B) := by
  have l := h.2.2.2 j
  unfold piece
  cases e : kind t j with
  | true =>
    rw [if_pos rfl,size_empty]
    exact m.R.least _
  | false =>
    rw [e] at l
    apply m.R.trans (P.project_fits (u := u) l.2)
    exact mul_l m.h _ (add_r m.h (Slots.size_le_of_occurs (h.occurs j)) _)

omit [View] in
private theorem sum {x y : m.R.Word} {i j : Nat}
    (hx : m.O.le (m.h.size x) (Padded.width i B))
    (hy : m.O.le (m.h.size y) (Padded.width j B)) :
    m.O.le (m.h.size (x ⋄ y)) (Padded.width (i+j) B) := by
  rw [size_cat,Padded.width,← m.R.add_emb,← m.h.mul_eq,m.R.add_mul,m.h.mul_eq,m.h.mul_eq]
  exact m.R.add_le_add hx hy

theorem Projects.bound (h : Projects P u B w) :
    m.O.le (m.h.size w) (Padded.width (projectRate P) B) := by
  rcases h with ⟨_,_,_,g,rfl⟩|⟨_,rfl⟩
  · exact sum (g.piece_bound P 0) (sum (g.piece_bound P 1) (g.piece_bound P 2))
  rw [size_empty]
  exact m.R.least _

end
end SIT.Sharp.Recast.CertTape.Local

import SIT.FragCheckGuard

/-! # Structural laws for guarded rank recognition, including failed guards -/
namespace SIT.FragCheck.Guarded
open FragDef FragTable FragScan Words FragPresentation
open Fold (W parser token_eq)
noncomputable section
variable {m : Model} {a x y u v : W m} {L : Fm} {i : Nat}

theorem head {d : Tok} (ne : d ≠ .all) (h : (parser m).form (m.R.word [d] ⋄ a))
    (L : Fm) (i : Nat) (b : Bool) :
    holds m L i b (m.R.word [d] ⋄ a) ↔
      Fold.body (parser m) i (prior m L i) (m.R.word [d]) a b (fun c w _ => holds m L i c w) := by
  have notAll : ¬ starts (m.R.word [d] ⋄ a) := by
    rintro ⟨u,h⟩
    exact ne ((token_eq ..).mp (FragWord.Word.same_cut m.ind h rfl).1)
  rw [unfold_holds h]
  constructor
  · rintro (⟨_,t,u,e,one,v⟩|⟨_,_,_,e,_⟩)
    · obtain ⟨rfl,rfl⟩ := FragWord.Word.same_cut m.ind e (show _ = t.scale from one.symm)
      exact v
    · exact (notAll ⟨_,e⟩).elim
  · exact fun v => Or.inl ⟨notAll,_,_,rfl,rfl,v⟩

theorem atom (a : Atom) (h : (parser m).form (m.R.word (atomWord a))) (L : Fm) (i : Nat) (b : Bool) :
    holds m L i b (m.R.word (atomWord a)) := by
  cases a <;> rw [atomWord,FragMatrixScan.cons_eq] at h ⊢ <;>
    rw [head (by decide) h] <;> simp [Fold.body,token_eq]

theorem neg (h : (parser m).form (m.R.word [.neg] ⋄ a)) (ha : (parser m).form a) (L : Fm) (i : Nat) (b : Bool) :
    holds m L i b (m.R.word [.neg] ⋄ a) ↔ holds m L i (!b) a := by
  rw [head (by decide) h]
  simp [Fold.body,token_eq,ha]

theorem imp (h : (parser m).form (m.R.word [.imp] ⋄ x ⋄ y)) (hx : (parser m).form x) (hy : (parser m).form y)
    (L : Fm) (i : Nat) (b : Bool) :
    holds m L i b (m.R.word [.imp] ⋄ x ⋄ y) ↔ holds m L i (!b) x ∧ holds m L i b y := by
  rw [head (by decide) h]
  simp [Fold.body,token_eq]
  constructor
  · rintro ⟨u,v,e,hu,_,h₁,h₂⟩
    obtain rfl := (parser m).free hx hu e
    obtain rfl := m.stream.leftCancel e
    exact ⟨h₁,h₂⟩
  · exact fun h => ⟨x,y,rfl,hx,hy,h⟩

theorem iff (h : (parser m).form (m.R.word [.iff] ⋄ x ⋄ y)) (hx : (parser m).form x) (hy : (parser m).form y)
    (L : Fm) (i : Nat) (b : Bool) :
    holds m L i b (m.R.word [.iff] ⋄ x ⋄ y) ↔
    holds m L i false x ∧ holds m L i true y ∧ holds m L i false y ∧ holds m L i true x := by
  rw [head (by decide) h]
  simp [Fold.body,token_eq]
  constructor
  · rintro ⟨u,v,e,hu,_,b⟩
    obtain rfl := (parser m).free hx hu e
    obtain rfl := m.stream.leftCancel e
    exact b
  · exact fun h => ⟨x,y,rfl,hx,hy,h⟩

def quantified (m : Model) (L : Fm) (i : Nat) (b : Bool) (a : W m) :=
  if b then 2 ≤ i ∧ prior m L i a else 1 ≤ i ∧ holds m L i false a

theorem bd (h : (parser m).form (m.R.word [.bd] ⋄ u ⋄ v ⋄ a)) (hu : u.isName) (hv : v.isName)
    (ha : (parser m).form a) (L : Fm) (i : Nat) (b : Bool) :
    holds m L i b (m.R.word [.bd] ⋄ u ⋄ v ⋄ a) ↔ quantified m L i b a := by
  rw [head (by decide) h]
  simp [Fold.body,token_eq,assoc]
  constructor
  · rintro ⟨w,z,d,e,hw,hz,_,t⟩
    obtain ⟨rfl,f⟩ := FragWord.Word.name_prefix m.ind hu hw e
    obtain ⟨rfl,rfl⟩ := FragWord.Word.name_prefix m.ind hv hz f
    exact t
  · exact fun h => ⟨u,v,a,rfl,hu,hv,ha,h⟩

theorem all (h : (parser m).form (m.R.word [.all] ⋄ x ⋄ a)) (hx : x.isName)
    (L : Fm) (i : Nat) (b : Bool) :
    holds m L i b (m.R.word [.all] ⋄ x ⋄ a) ↔
    ∃ g d : W m, a = m.R.word [.imp] ⋄ g ⋄ d ∧ (parser m).form g ∧
      Guard L x g ∧ (parser m).form d ∧ holds m L i b d := by
  rw [unfold_holds h]
  constructor
  · rintro (⟨n,_⟩|⟨y,g,d,e,hy,p⟩)
    · exact (n ⟨_,rfl⟩).elim
    · obtain ⟨rfl,he⟩ := FragWord.Word.name_prefix m.ind hx hy (m.stream.leftCancel e)
      exact ⟨g,d,he,p⟩
  · rintro ⟨g,d,rfl,p⟩
    exact Or.inr ⟨x,g,d,rfl,hx,p⟩

theorem bind (h : (parser m).form (m.R.word [.all] ⋄ x ⋄ m.R.word [.imp] ⋄ y ⋄ a))
    (hx : x.isName) (hy : (parser m).form y) (ha : (parser m).form a)
    (L : Fm) (i : Nat) (b : Bool) :
    holds m L i b (m.R.word [.all] ⋄ x ⋄ m.R.word [.imp] ⋄ y ⋄ a) ↔
      Guard L x y ∧ holds m L i b a := by
  rw [all h hx]
  constructor
  · rintro ⟨g,d,e,hg,p,_,q⟩
    have h' := m.stream.leftCancel e
    obtain rfl := (parser m).free hy hg h'
    obtain rfl := m.stream.leftCancel h'
    exact ⟨p,q⟩
  · exact fun ⟨p,q⟩ => ⟨y,a,rfl,hy,p,ha,q⟩

theorem reject {d : Tok} (ne : d ≠ .imp)
    (h : (parser m).form (m.R.word [.all] ⋄ x ⋄ m.R.word [d] ⋄ a))
    (hx : x.isName) (L : Fm) (i : Nat) (b : Bool) :
    ¬ holds m L i b (m.R.word [.all] ⋄ x ⋄ m.R.word [d] ⋄ a) := by
  rw [all h hx]
  rintro ⟨_,_,e,_⟩
  exact ne ((token_eq ..).mp (FragWord.Word.same_cut m.ind e rfl).1)

end
end SIT.FragCheck.Guarded

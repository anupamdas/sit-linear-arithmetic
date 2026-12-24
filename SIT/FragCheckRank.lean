import SIT.FragCheckRankStep

/-!
# The rank predicate on arbitrary internal formula words

One pair of masks suffices for each fixed level. References one level
down use the already constructed two-sided predicate. Ordinary Lean
induction is only over the standard fragment index.
-/

namespace SIT.FragCheck.Fold
open FragDef FragTable FragScan Words
noncomputable section
variable {m : Model} (G : Parser m)

structure Level (m : Model) where
  holds : Bool → W m → Prop
  delta : ∀ b, Delta m.h (holds b)

def next (i : Nat) {lower : W m → Prop} (hl : Delta m.h lower) : Level m :=
  ⟨root (engine G i hl),root_def (engine G i hl)⟩

private theorem bottom (m : Model) : Delta m.h (fun _ => False) := by
  intro Γ a ha
  exact (ha.eq ha).neg.congr (fun _ => by simp)

def levels : Nat → Level m
  | 0 => next G 0 (lower := fun _ => False) (bottom m)
  | i + 1 => next G (i+1) (lower := (levels i).holds false) ((levels i).delta false)

def holds (i : Nat) := (levels G i).holds

def prior : Nat → W m → Prop
  | 0 => fun _ => False
  | i + 1 => holds G i false

theorem holds_def (i : Nat) (b : Bool) : Delta m.h (holds G i b) :=
  (levels G i).delta b

variable {G} {a x y u v : W m} {i : Nat}

theorem unfold_holds (h : G.form a) (i : Nat) (b : Bool) :
    holds G i b a ↔ rule G i (prior G i) a b (fun c d _ => holds G i c d) := by
  cases i with
  | zero => exact root_eq (engine G 0 (lower := fun _ => False) (bottom m)) h b
  | succ i => exact root_eq (engine G (i+1) (lower := (levels G i).holds false) ((levels G i).delta false)) h b

theorem head {d : Tok} (h : G.form (m.R.word [d] ⋄ a)) (i : Nat) (b : Bool) :
    holds G i b (m.R.word [d] ⋄ a) ↔
      body G i (prior G i) (m.R.word [d]) a b (fun c w _ => holds G i c w) := by
  rw [unfold_holds h]
  constructor
  · rintro ⟨t,u,e,one,v⟩
    obtain ⟨rfl,rfl⟩ := FragWord.Word.same_cut m.ind e (show _ = t.scale from one.symm)
    exact v
  · exact fun v => ⟨_,_,rfl,rfl,v⟩

theorem token_eq (m : Model) (d e : Tok) : m.R.word [d] = m.R.word [e] ↔ d = e :=
  ⟨fun h => (List.cons.inj (m.R.word_inj h)).1,fun h => h ▸ rfl⟩

theorem atom (a : Atom) (h : G.form (m.R.word (atomWord a))) (i : Nat) (b : Bool) :
    holds G i b (m.R.word (atomWord a)) := by
  cases a <;> rw [atomWord,FragMatrixScan.cons_eq] at h ⊢ <;>
    rw [head h] <;> simp [body,token_eq]

theorem neg (h : G.form (m.R.word [.neg] ⋄ a)) (ha : G.form a) (i : Nat) (b : Bool) :
    holds G i b (m.R.word [.neg] ⋄ a) ↔ holds G i (!b) a := by
  rw [head h]
  simp [body,token_eq,ha]

theorem imp (h : G.form (m.R.word [.imp] ⋄ x ⋄ y)) (hx : G.form x) (hy : G.form y)
    (i : Nat) (b : Bool) :
    holds G i b (m.R.word [.imp] ⋄ x ⋄ y) ↔ holds G i (!b) x ∧ holds G i b y := by
  rw [head h]
  simp [body,token_eq]
  constructor
  · rintro ⟨u,v,e,hu,_,h₁,h₂⟩
    obtain rfl := G.free hx hu e
    obtain rfl := m.stream.leftCancel e
    exact ⟨h₁,h₂⟩
  · exact fun h => ⟨x,y,rfl,hx,hy,h⟩

theorem iff (h : G.form (m.R.word [.iff] ⋄ x ⋄ y)) (hx : G.form x) (hy : G.form y)
    (i : Nat) (b : Bool) :
    holds G i b (m.R.word [.iff] ⋄ x ⋄ y) ↔
    holds G i false x ∧ holds G i true y ∧ holds G i false y ∧ holds G i true x := by
  rw [head h]
  simp [body,token_eq]
  constructor
  · rintro ⟨u,v,e,hu,_,b⟩
    obtain rfl := G.free hx hu e
    obtain rfl := m.stream.leftCancel e
    exact b
  · exact fun h => ⟨x,y,rfl,hx,hy,h⟩

def quantified (G : Parser m) (i : Nat) (b : Bool) (a : W m) :=
  if b then 2 ≤ i ∧ prior G i a else 1 ≤ i ∧ holds G i false a

theorem all (h : G.form (m.R.word [.all] ⋄ u ⋄ a)) (hu : u.isName) (ha : G.form a)
    (i : Nat) (b : Bool) :
    holds G i b (m.R.word [.all] ⋄ u ⋄ a) ↔ quantified G i b a := by
  rw [head h]
  simp [body,token_eq]
  constructor
  · rintro ⟨v,d,e,hv,_,z⟩
    obtain ⟨rfl,rfl⟩ := FragWord.Word.name_prefix m.ind hu hv e
    exact z
  · exact fun h => ⟨u,a,rfl,hu,ha,h⟩

theorem bd (h : G.form (m.R.word [.bd] ⋄ u ⋄ v ⋄ a)) (hu : u.isName) (hv : v.isName)
    (ha : G.form a) (i : Nat) (b : Bool) :
    holds G i b (m.R.word [.bd] ⋄ u ⋄ v ⋄ a) ↔ quantified G i b a := by
  rw [head h]
  simp [body,token_eq,assoc]
  constructor
  · rintro ⟨w,z,d,e,hw,hz,_,t⟩
    obtain ⟨rfl,f⟩ := FragWord.Word.name_prefix m.ind hu hw e
    obtain ⟨rfl,rfl⟩ := FragWord.Word.name_prefix m.ind hv hz f
    exact t
  · exact fun h => ⟨u,v,a,rfl,hu,hv,ha,h⟩

end
end SIT.FragCheck.Fold

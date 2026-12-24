import Bridge.AxiomRows
import Bridge.Request

/-!
# Charging name comparisons to the displayed axiom vertices

For each fixed diagram and ordered pair of its fixed vertices, ask
for their comparison when they are names. The default is a pair of
copies of the shortest name. No pair from unrelated lines is needed.
-/
namespace SIT.Sharp.Recast.Axiom
variable [View]
open FragDef Names
noncomputable section
variable {m : World} {Γ : Ctx m.D} {a : m.R.Word} {W : List Nat}
  {L : List (Script W)} {b : Script W} {i j : Term} {ρ : Env m}

abbrev Job (W : List Nat) := Script W × Term × Term

def jobs (L : List (Script W)) : List (Job W) :=
  L.flatMap fun b => b.scheme.root.subs.flatMap fun i => b.scheme.root.subs.map (b,i,·)

theorem job_iff : (b,i,j) ∈ jobs L ↔
    b ∈ L ∧ i ∈ b.scheme.root.subs ∧ j ∈ b.scheme.root.subs := by
  simp [jobs]
  constructor
  · rintro ⟨_,g,_,h,_,k,rfl,rfl,rfl⟩
    exact ⟨g,h,k⟩
  · exact fun ⟨g,h,k⟩ => ⟨b,g,i,h,j,k,rfl,rfl,rfl⟩

def Wants (b : Script W) (i j : Term) (a : m.R.Word) (ρ : Env m) :=
  Hits b.scheme a ρ ∧ (ρ i).isName ∧ (ρ j).isName

def task (a : m.R.Word) (t : Job W) (r : Request m) :=
  (∃ ρ, Wants t.1 t.2.1 t.2.2 a ρ ∧ r=(ρ t.2.1,ρ t.2.2)) ∨
  ((¬∃ ρ, Wants t.1 t.2.1 t.2.2 a ρ) ∧ r=(m.R.word [.v],m.R.word [.v]))

theorem asked (a : m.R.Word) {t : Job W} (ht : t ∈ jobs L) : Asked a (task a t) := by
  rcases t with ⟨b,i,j⟩
  obtain ⟨_,hi,hj⟩ := job_iff.mp ht
  constructor
  · by_cases h : ∃ ρ, Wants b i j a ρ
    · obtain ⟨ρ,g⟩ := h
      exact ⟨_,.inl ⟨_,g,rfl⟩⟩
    exact ⟨_,.inr ⟨h,rfl⟩⟩
  · rintro _ _ (⟨ρ,h,rfl⟩|⟨n,rfl⟩) (⟨σ,g,rfl⟩|⟨k,rfl⟩)
    · cases Hits.unique b.good h.1 g.1
      rfl
    · exact (k ⟨_,h⟩).elim
    · exact (n ⟨_,g⟩).elim
    · rfl
  · rintro _ (⟨ρ,h,rfl⟩|⟨_,rfl⟩)
    · have le (i) (hi : i ∈ b.scheme.root.subs) :=
        m.R.trans (Slots.size_le_of_occurs (h.1.1.1 i hi)) (le_add m.h _ m.O.one)
      exact ⟨h.2.1,h.2.2,le i hi,le j hj⟩
    exact ReadyRequest.default _

theorem Wants.bind {A : WFn m.h Γ} (h : Counted m Γ A)
    {Q : Γ.X → Env m → Prop}
    (k : ∀ {Δ : Ctx m.D} {r : Δ.X → Γ.X}, Ext Δ Γ r → ∀ {f : Δ.X → Env m},
      CountedEnv m Δ f → Pred m.O Δ (fun y => Q (r y) (f y))) :
    Pred m.O Γ (fun y => ∃ ρ, Wants b i j (A y) ρ ∧ Q y ρ) := by
  refine (Hits.bind h (s := b.scheme) (Q := fun y ρ =>
    ((ρ i).isName ∧ (ρ j).isName) ∧ Q y ρ) ?_).congr (fun _ => by simp only [Wants,and_assoc])
  intro Δ r e f hf
  exact ((hf i).toWordDef.isName.and (hf j).toWordDef.isName).and (k e hf)

theorem read_task {A : WFn m.h Γ} (h : Counted m Γ A) (t : Job W) :
    Names.Reader m Γ (fun y => task (A y) t) := by
  rcases t with ⟨b,i,j⟩
  intro Δ r e F k
  have left := Wants.bind (b := b) (i := i) (j := j) (h.lift e)
    (Q := fun y ρ => F y (ρ i,ρ j))
    (fun {_ _} l {_} hf => k l (hf i).toWordDef (hf j).toWordDef)
  have yes := Wants.bind (b := b) (i := i) (j := j) (h.lift e)
    (Q := fun _ ρ => ρ i = ρ i)
    (fun {_ _} _ {_} hf => (hf i).toWordDef.eq (hf i).toWordDef)
  have v := WordDef.word m Δ [.v]
  have idE : Ext Δ Δ id := ⟨Nat.le_refl _,fun h => h⟩
  refine (left.or (yes.neg.and (k idE v v))).congr ?_
  intro y
  simp only [and_true]
  constructor
  · rintro (⟨ρ,g,t⟩|⟨no,t⟩)
    · exact ⟨_,.inl ⟨_,g,rfl⟩,t⟩
    exact ⟨_,.inr ⟨no,rfl⟩,t⟩
  · rintro ⟨_,⟨ρ,g,rfl⟩|⟨no,rfl⟩,v⟩
    · exact .inl ⟨_,g,v⟩
    exact .inr ⟨no,v⟩

end
end SIT.Sharp.Recast.Axiom

import Bridge.GenRequest

/-!
# Keeping all replies to a fixed list of name requests

The data parameters and the inputs to the requests stay fixed during
verification. Only ordinary membership in the current proof prefix is
tested. No value of a nonstandard formula is evaluated.
-/
namespace SIT.Sharp.Recast.Names
variable [View]
open FragDef Semantics Build
noncomputable section
variable {m : World} {Γ : Ctx m.D} {p : m.R.Word} {W : List Nat} {d : Nat}
  {u : Data p d W} {x y q : WFn m.h Γ}

omit [View] in
private theorem self (Γ : Ctx m.D) : Ext Γ Γ id := ⟨Nat.le_refl _,fun h => h⟩

private theorem have_name (h : u.Readers Γ) (hx : WordDef m Γ x) (hq : WordDef m Γ q) :
    Pred m.O Γ (fun t => ∀ a, u.name (x t) a →
      m.stream.member (q t) (certificate (truth (x t = m.R.word [.v])) a)) := by
  refine (h.name (self Γ) hx (G:=fun t a =>
    ¬m.stream.member (q t) (certificate (truth (x t = m.R.word [.v])) a)) ?_).neg.congr ?_
  · intro Δ s e a ha
    apply Pred.neg
    have flag := (hx.lift e).eq (WordDef.word m Δ [.v])
    have check (b : Bool) := (hq.lift e).member (certificate.defn b ha)
    refine ((flag.and (check true)).or (flag.neg.and (check false))).congr ?_
    intro t
    by_cases f : x (s t) = m.R.word [.v] <;> simp [truth,f]
  · intro t
    simp

private theorem have_apart (h : u.Readers Γ) (hx : WordDef m Γ x)
    (hy : WordDef m Γ y) (hq : WordDef m Γ q) :
    Pred m.O Γ (fun t => ∀ a b, u.name (x t) a → u.name (y t) b →
      x t ≠ y t → m.stream.member (q t) (separated a b)) := by
  refine (h.name (self Γ) hx (G := fun t a => ∃ b, u.name (y t) b ∧ x t ≠ y t ∧
    ¬m.stream.member (q t) (separated a b)) ?_).neg.congr ?_
  · intro Δ s e a ha
    apply h.name e (hy.lift e) (G := fun z b => x (s z) ≠ y (s z) ∧
      ¬m.stream.member (q (s z)) (separated (a z) b))
    intro Θ f g b hb
    exact ((hx.eq hy).lift (e.comp g)).neg.and
      ((hq.lift (e.comp g)).member (separated.defn (ha.lift g) hb)).neg
  · intro t
    constructor
    · intro no a b f g ne
      exact Classical.byContradiction fun bad => no ⟨_,f,_,g,ne,bad⟩
    · rintro all ⟨a,f,b,g,ne,bad⟩
      exact bad (all a b f g ne)

theorem Answered.defn (h : u.Readers Γ) (hx : WordDef m Γ x)
    (hy : WordDef m Γ y) (hq : WordDef m Γ q) :
    Pred m.O Γ (fun t => Answered u (x t,y t) (q t)) := by
  refine ((have_name h hx hq).and ((have_name h hy hq).and (have_apart h hx hy hq))).congr ?_
  intro t
  exact ⟨fun ⟨a,b,c⟩ => ⟨fun {_} => a _,fun {_} => b _,fun {_ _} => c _ _⟩,
    fun r => ⟨fun _ => r.left,fun _ => r.right,fun _ _ => r.apart⟩⟩

variable {I : Type} {xs : List I} {H : m.R.Word → I → Request m → Prop}

def Answers (u : Data p d W) (xs : List I) (H : m.R.Word → I → Request m → Prop)
    (A q : m.R.Word) := ∀ i ∈ xs, ∀ r, H A i r → Answered u r q

theorem Answers.stable : CertTape.Stable (Answers u xs H) :=
  fun {_ _ _} e h i hi r w => (h i hi r w).extend e

theorem Answers.defn (h : u.Readers Γ)
    (read : ∀ i ∈ xs, ∀ {Δ : Ctx m.D} {f : Δ.X → Γ.X}, Ext Δ Γ f →
      ∀ {A : WFn m.h Δ}, Counted m Δ A → Reader m Δ (fun t => H (A t) i)) :
    CertTape.FactDef p d Γ (Answers u xs H) := by
  intro Δ f e A v hA hv _
  have entry (i) (hi : i ∈ xs) :
      Pred m.O Δ (fun t => ∀ r, H (A t) i r → Answered u r (v t)) := by
    refine ((read i hi e hA) (self Δ)
      (F := fun t r => ¬Answered u r (v t)) ?_).neg.congr ?_
    · intro Θ _ g x y hx hy
      exact (Answered.defn (h.lift (e.comp g)) hx hy (hv.toWordDef.lift g)).neg
    · intro t; simp
  clear read
  induction xs with
  | nil => exact (hv.toWordDef.eq hv.toWordDef).congr (by simp [Answers])
  | cons i is ih =>
    exact ((entry i (by simp)).and
      (ih (fun j hj => entry j (List.mem_cons_of_mem _ hj)))).congr
      (fun _ => by simp only [Answers,List.forall_mem_cons])

theorem certificates {q : m.R.Word}
    (all : ∀ A, Mark.retained FragLengthGraph.lengthF p d A →
      CertTape.More u (Answers u xs H) A q)
    (gen : ∃ i ∈ xs, ∀ A, H A i = quantifier A) :
    Padded.Certificates q u := by
  obtain ⟨i,hi,g⟩ := gen
  refine ⟨fun _ h => (all _ (Mark.line_retained _ d h)).1.1,?_⟩
  intro x y ha hx v hv
  have facts := (all _ (Mark.line_retained _ d ha)).2 i hi (x,x)
  rw [g] at facts
  exact (facts (.inl ⟨_,⟨hx,y,rfl⟩,rfl⟩)).left hv

end
end SIT.Sharp.Recast.Names

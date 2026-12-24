import Bridge.BindRows
import Bridge.Answers

/-!
# Guarded-name requests at a sorted row

Each of three possible name arguments is compared with the binder
and with the four reserved variable names. The fixed literal is asked
for only when its unary length fits the argument's own printed length.
-/
namespace SIT.Sharp.Recast.Node.Bind
variable [View]
open FragDef Words Build Names
noncomputable section
variable {m : World} {Γ : Ctx m.D} {B x y a b p q : m.R.Word}
    {i j : Nat} {ρ : Nat → m.R.Word} {t : Tree} {d : Nat} {W : List Nat} {u : Data p d W}

def jobList : List (Nat × Nat) :=
  [0,1,2].flatMap fun j => [0,1,2,3,4].map (j,·)

omit [View] in
theorem job (ht : t ∈ patterns) (hj : j ∈ 0 :: t.used) (hi : i ∈ [0,1,2,3,4]) :
    (j,i) ∈ jobList := by
  have l : j ∈ [0,1,2] := by
    simp only [patterns,List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp [Tree.used,half,shift,sharp,size] at hj ⊢ <;> omega
  exact List.mem_flatMap.mpr ⟨j,l,List.mem_map.mpr ⟨i,hi,rfl⟩⟩

def Need (B : m.R.Word) (j : Nat) (x y : m.R.Word) :=
  ∃ t ρ a, First B t ρ a ∧ j ∈ 0 :: t.used ∧ x = ρ j ∧ y = ρ 0

def against (x y : m.R.Word) (i : Nat) : m.R.Word := by
  classical
  exact if i = 0 then y else
    if m.O.le (m.h.size (m.R.word (varWord i))) (m.h.size x)
    then m.R.word (varWord i) else x

def task (B : m.R.Word) (k : Nat × Nat) (r : Request m) :=
  (∃ x y, Need B k.1 x y ∧ r = (x,against x y k.2)) ∨
  ((¬ ∃ x y, Need B k.1 x y) ∧ r = (m.R.word [.v],m.R.word [.v]))

theorem Need.unique (h : Need B j x y) (g : Need B j a b) : x=a ∧ y=b := by
  obtain ⟨t,ρ,_,f,_,rfl,rfl⟩ := h
  obtain ⟨_,_,_,k,_,rfl,rfl⟩ := g
  cases (First.unique f k).2.1
  exact ⟨rfl,rfl⟩

theorem Need.valid (h : Need B j x y) (i : Nat) : ReadyRequest B (x,against x y i) := by
  classical
  obtain ⟨t,ρ,a,f,e,rfl,rfl⟩ := h
  have g := First.matches f
  have n : (ρ j).isName := by
    rcases List.mem_cons.mp e with rfl|e
    · exact g.2.1.1.1
    exact g.2.1.name j e
  have le (i) (hi : i ∈ 0 :: t.used) :=
    m.R.trans (Slots.size_le_of_occurs (g.1.1 i hi)) (le_add m.h _ m.O.one)
  change ReadyRequest B (ρ j,against (ρ j) (ρ 0) i)
  rw [against]
  split
  · exact ⟨n,g.2.1.1.1,le j e,le 0 (List.mem_cons_self ..)⟩
  split
  · rename_i h
    exact ⟨n,(Sharp.Names.Index.standard m i).1,le j e,m.R.trans h (le j e)⟩
  exact ⟨n,n,le j e,le j e⟩

theorem asked (B : m.R.Word) {t : Nat × Nat} (_ht : t ∈ jobList) :
    Asked B (task B t) := by
  constructor
  · by_cases e : ∃ x y, Need B t.1 x y
    · obtain ⟨x,y,g⟩ := e
      exact ⟨_,.inl ⟨_,_,g,rfl⟩⟩
    exact ⟨_,.inr ⟨e,rfl⟩⟩
  · rintro _ _ (⟨_,_,h,rfl⟩|⟨n,rfl⟩) (⟨_,_,g,rfl⟩|⟨k,rfl⟩)
    · obtain ⟨rfl,rfl⟩ := h.unique g
      rfl
    · exact (k ⟨_,_,h⟩).elim
    · exact (n ⟨_,_,g⟩).elim
    · rfl
  · rintro _ (⟨_,_,h,rfl⟩|⟨_,rfl⟩)
    · exact h.valid _
    exact ReadyRequest.default _

theorem Need.bind {A : WFn m.h Γ} (ha : Counted m Γ A) (j : Nat)
    {Q : Γ.X → m.R.Word → m.R.Word → Prop}
    (k : ∀ {Δ : Ctx m.D} {r : Δ.X → Γ.X}, Ext Δ Γ r → ∀ {x y : WFn m.h Δ},
      WordDef m Δ x → WordDef m Δ y → Pred m.O Δ (fun z => Q (r z) (x z) (y z))) :
    Pred m.O Γ (fun z => ∃ x y, Need (A z) j x y ∧ Q z x y) := by
  refine (First.bind ha (Q := fun z t ρ _ => j ∈ 0 :: t.used ∧ Q z (ρ j) (ρ 0)) ?_).congr ?_
  · intro t _ Δ r e ρ a hρ _
    by_cases h : j ∈ 0 :: t.used
    · exact (k e (hρ j) (hρ 0)).congr (fun _ => (and_iff_right h).symm)
    exact ((hρ 0).eq (hρ 0)).neg.congr (fun _ => by simp [h])
  · intro z
    constructor
    · rintro ⟨t,ρ,a,h,e,w⟩
      exact ⟨_,_,⟨t,ρ,a,h,e,rfl,rfl⟩,w⟩
    · rintro ⟨_,_,⟨t,ρ,a,h,e,rfl,rfl⟩,w⟩
      exact ⟨_,_,_,h,e,w⟩

theorem read_task {A : WFn m.h Γ} (ha : Counted m Γ A) (t : Nat × Nat) :
    Names.Reader m Γ (fun y => task (A y) t) := by
  classical
  intro Δ r e F k
  have left : Pred m.O Δ (fun y => ∃ x z, Need (A (r y)) t.1 x z ∧ F y (x,against x z t.2)) := by
    apply Need.bind (ha.lift e)
    intro Θ s g x z hx hz
    by_cases a : t.2=0
    · exact (k g hx hz).congr (fun _ => by simp [against,a])
    have lit := WordDef.word m Θ (varWord t.2)
    have le := lit.size.leS hx.size
    refine ((le.and (k g hx lit)).or (le.neg.and (k g hx hx))).congr ?_
    intro y
    by_cases h : m.O.le (m.h.size (m.R.word (varWord t.2))) (m.h.size (x y)) <;>
      simp [against,a,h]
  have yes := Need.bind (ha.lift e) t.1 (Q := fun _ x _ => x=x)
    (fun {_ _} _ {_ _} hx _ => hx.eq hx)
  have v := WordDef.word m Δ [.v]
  have idE : Ext Δ Δ id := ⟨Nat.le_refl _,fun h => h⟩
  refine (left.or (yes.neg.and (k idE v v))).congr ?_
  intro y
  simp only [and_true]
  constructor
  · rintro (⟨x,z,g,h⟩|⟨no,h⟩)
    · exact ⟨_,.inl ⟨x,z,g,rfl⟩,h⟩
    exact ⟨_,.inr ⟨no,rfl⟩,h⟩
  · rintro ⟨_,⟨x,z,g,rfl⟩|⟨no,rfl⟩,h⟩
    · exact .inl ⟨x,z,g,h⟩
    exact .inr ⟨no,h⟩

end
end SIT.Sharp.Recast.Node.Bind

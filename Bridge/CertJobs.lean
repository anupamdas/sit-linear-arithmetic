import Bridge.Answers
import Bridge.CertRead

/-!
# A fixed list of name requests for a local formula row

Each of three positions has one request for its name certificate and
four possible comparisons against the distinguished names. A comparison
uses a real second name only when it fits the first name's length.
Every other job uses the shortest legal pair.
-/
namespace SIT.Sharp.Recast.CertTape.Local
variable [View]
open FragDef Grammar Words
open Recast.Names (Request Asked Reader ReadyRequest Answers)
open Node.Plain (J)
noncomputable section
variable {m : World} {p B : m.R.Word} {d : Nat} {W : List Nat}
    {u : Build.Data p d W} {Γ : Ctx m.D} {A : WFn m.h Γ}

abbrev Job := J × Nat

def jobList : List Job := [0,1,2].flatMap fun j => [0,1,2,3,4].map (j,·)

omit [View] in
theorem job_mem (j : J) {i : Nat} (hi : i ∈ [0,1,2,3,4]) : (j,i) ∈ jobList := by
  refine List.mem_flatMap.mpr ⟨j,?_,List.mem_map.mpr ⟨i,hi,rfl⟩⟩
  rcases ix j with rfl|rfl|rfl <;> simp

def Want (u : Build.Data p d W) (B : m.R.Word) (j : Job) (v : m.R.Word) :=
  ∃ t x f, Args u B t x f ∧ kind t j.1 = false ∧ v = x j.1 ∧
    m.O.le (m.h.size (m.R.word (varWord j.2))) (m.h.size v)

def task (u : Build.Data p d W) (B : m.R.Word) (j : Job) (r : Request m) :=
  (∃ v, Want u B j v ∧ r = (v,m.R.word (varWord j.2))) ∨
    ((¬∃ v, Want u B j v) ∧ r = (m.R.word [.v],m.R.word [.v]))

theorem Want.unique {j : Job} {v w : m.R.Word} (h : Want u B j v) (g : Want u B j w) : v=w := by
  obtain ⟨t,x,f,h,_,rfl,_⟩ := h
  obtain ⟨s,y,g,k,_,rfl,_⟩ := g
  rw [(h.unique k).2.1]

theorem asked (u : Build.Data p d W) (B : m.R.Word) {j : Job} (_hj : j ∈ jobList) :
    Asked B (task u B j) := by
  constructor
  · by_cases h : ∃ v, Want u B j v
    · obtain ⟨v,g⟩ := h
      exact ⟨_,.inl ⟨v,g,rfl⟩⟩
    exact ⟨_,.inr ⟨h,rfl⟩⟩
  · rintro _ _ (⟨v,h,rfl⟩|⟨n,rfl⟩) (⟨w,g,rfl⟩|⟨k,rfl⟩)
    · rw [h.unique g]
    · exact (k ⟨_,h⟩).elim
    · exact (n ⟨_,g⟩).elim
    · rfl
  · rintro _ (⟨_,⟨t,x,f,h,k,rfl,l⟩,rfl⟩|⟨_,rfl⟩)
    · have e := h.2.2.2 j.1
      rw [k] at e
      have le := m.R.trans (Slots.size_le_of_occurs (h.occurs j.1)) (le_add m.h _ m.O.one)
      exact ⟨e.1,FragWord.Word.var_name m.ind m.R _,le,m.R.trans l le⟩
    exact ReadyRequest.default _

theorem Want.bind (hr : u.Readers Γ) (hb : Counted m Γ A) (j : Job)
    {Q : Γ.X → m.R.Word → Prop} (hQ : Build.OnWords m Γ Q) :
    Pred m.O Γ (fun y => ∃ v, Want u (A y) j v ∧ Q y v) := by
  refine (Args.bind hr hb (F := fun y t x _ => kind t j.1 = false ∧
    m.O.le (m.h.size (m.R.word (varWord j.2))) (m.h.size (x j.1)) ∧ Q y (x j.1)) ?_).congr ?_
  · intro t _ Δ s e x f hx _
    by_cases k : kind t j.1 = false
    · exact (((WordDef.word m Δ (varWord j.2)).size.leS (hx j.1).size).and
        (hQ e (hx j.1).toWordDef)).congr (by simp [k])
    exact ((hx j.1).toWordDef.eq (hx j.1).toWordDef).neg.congr (by simp [k])
  · intro y
    exact ⟨fun ⟨t,x,f,r,k,l,q⟩ => ⟨_,⟨t,x,f,r,k,rfl,l⟩,q⟩,
      fun ⟨_,⟨t,x,f,r,k,e,l⟩,q⟩ => ⟨t,x,f,r,k,e ▸ l,e ▸ q⟩⟩

theorem read_task (hr : u.Readers Γ) (hb : Counted m Γ A) (j : Job) :
    Names.Reader m Γ (fun y => task u (A y) j) := by
  intro Δ r e F k
  have left := Want.bind (hr.lift e) (hb.lift e) j
    (Q := fun y v => F y (v,m.R.word (varWord j.2)))
    (fun {_ _} l {_} hv => k l hv (.word _ _ _))
  have yes := Want.bind (hr.lift e) (hb.lift e) j (Q := fun _ v => v=v)
    (fun {_ _} _ {_} hv => hv.eq hv)
  have v := WordDef.word m Δ [.v]
  have idE : Ext Δ Δ id := ⟨Nat.le_refl _,fun h => h⟩
  refine (left.or (yes.neg.and (k idE v v))).congr ?_
  intro y
  simp only [and_true]
  constructor
  · rintro (⟨_,g,t⟩|⟨no,t⟩)
    · exact ⟨_,.inl ⟨_,g,rfl⟩,t⟩
    exact ⟨_,.inr ⟨no,rfl⟩,t⟩
  · rintro ⟨_,⟨_,g,rfl⟩|⟨no,rfl⟩,v⟩
    · exact .inl ⟨_,g,v⟩
    exact .inr ⟨no,v⟩

end
end SIT.Sharp.Recast.CertTape.Local

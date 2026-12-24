import SIT.SharpSlotLines

/-!
# One region per path, one slot per printed line

The only list here is the standard list of pattern paths. Positions,
lengths and lines live in the arbitrary model.
-/
namespace SIT.Sharp.Slots
noncomputable section
open FragBuss FragDef FragCheck.Pattern Semantics.RingOps

structure Pick (m : World) where
  select : m.R.Word → m.R.Word → Prop
  single : ∀ {a b c}, select a b → select a c → b=c
  inside : ∀ {a b}, select a b → Occurs m.stream b a
  sharp : ∀ {Γ : Ctx m.D} {a b : WFn m.h Γ}, Counted m Γ a → WordDef m Γ b →
    Pred m.O Γ (fun x => select (a x) (b x))

variable {m : World} {p b c : m.R.Word} {s i j k d : m.D} {ls : List (Pick m)}

def Key (p : m.R.Word) : List (Pick m) → m.D → m.D → m.R.Word → Prop
  | [], _, _, _ => False
  | u::us,s,i,b => (∃ r a, m.stream.segment p r a ∧ i=m.O.add s (m.h.size r) ∧ u.select a b) ∨
    Key p us (m.O.add s (m.h.size p)) i b

def limit (p : m.R.Word) (ls : List (Pick m)) (s : m.D) :=
  m.O.add s (m.O.mul (m.R.emb ls.length) (m.h.size p))

theorem limit_cons (p : m.R.Word) (u : Pick m) (us : List (Pick m)) (s : m.D) :
    limit p (u::us) s = limit p us (m.O.add s (m.h.size p)) := by
  have e : m.R.emb (us.length+1) = m.O.succ (m.R.emb us.length) := by
    rw [Functional.Ops.succ,← m.h.emb_one,← m.h.add_eq,m.R.add_emb]
  rw [limit,limit,List.length_cons,e,succ_mul m.h,m.h.discrete.add_comm (m.O.mul ..),
    m.h.discrete.add_assoc]

theorem head_room {u : Pick m} {a r : m.R.Word} (f : m.stream.segment p r a)
    (e : u.select a b) (le : m.O.le k (m.h.size b)) (s : m.D) :
    ¬ m.O.le (m.O.add s (m.h.size p)) (m.O.add (m.O.add s (m.h.size r)) k) := by
  rw [m.h.discrete.add_assoc,m.h.discrete.add_comm s,m.h.discrete.add_comm s]
  exact fun bad => line_room f (m.h.discrete.trans le (size_le_of_occurs (u.inside e)))
    ((m.h.discrete.add_le ..).mpr bad)

theorem Key.lower (f : Key p ls s i b) : m.O.le s i := by
  induction ls generalizing s with
  | nil => exact False.elim f
  | cons u us ih =>
    rcases f with ⟨r,_,_,rfl,_⟩ | g
    · exact le_add m.h _ _
    · exact m.h.discrete.trans (le_add m.h _ _) (ih g)

theorem Key.upper (f : Key p ls s i b) (le : m.O.le k (m.h.size b)) :
    ¬m.O.le (limit p ls s) (m.O.add i k) := by
  induction ls generalizing s with
  | nil => exact False.elim f
  | cons u us ih =>
    rw [limit_cons]
    rcases f with ⟨r,_,e,rfl,h⟩ | g
    · exact fun l => head_room e h le s (m.h.discrete.trans (le_add m.h _ _) l)
    · exact ih g

theorem Key.disjoint (f : Key p ls s i b) (g : Key p ls s j c)
    (lb : m.O.le k (m.h.size b)) (lc : m.O.le d (m.h.size c)) (eq : m.O.add i k=m.O.add j d) :
    i=j ∧ b=c ∧ k=d := by
  induction ls generalizing s with
  | nil => exact False.elim f
  | cons u us ih =>
    rcases f with ⟨r,a,h,rfl,e⟩|f <;> rcases g with ⟨q,v,t,rfl,l⟩|g
    · rw [m.h.discrete.add_assoc,m.h.discrete.add_assoc,m.h.discrete.add_comm s,
        m.h.discrete.add_comm s] at eq
      obtain ⟨rfl,rfl,rfl⟩ := line_disjoint h t
        (m.h.discrete.trans lb (size_le_of_occurs (u.inside e)))
        (m.h.discrete.trans lc (size_le_of_occurs (u.inside l))) (m.h.discrete.add_cancel eq)
      exact ⟨rfl,u.single e l,rfl⟩
    · exact False.elim (head_room h e lb s (eq.symm ▸ m.h.discrete.trans
        (Key.lower g) (le_add m.h _ _)))
    · exact False.elim (head_room t l lc s (eq ▸ m.h.discrete.trans
        (Key.lower f) (le_add m.h _ _)))
    · exact ih f g

theorem Key.single (f : Key p ls s i b) (g : Key p ls s i c) : b=c :=
  (f.disjoint g (m.h.discrete.least _) (m.h.discrete.least _) rfl).2.1

theorem exists_key {u : Pick m} {a : m.R.Word} (mem : u ∈ ls)
    (h : m.stream.member p a) (e : u.select a b) (s : m.D) :
    ∃ i, Key p ls s i b := by
  induction ls generalizing s with
  | nil => simp at mem
  | cons v vs ih =>
    rcases List.mem_cons.mp mem with rfl|hv
    · obtain ⟨r,hr⟩ := h
      exact ⟨_,Or.inl ⟨r,a,hr,rfl,e⟩⟩
    · obtain ⟨j,g⟩ := ih hv (m.O.add s (m.h.size p))
      exact ⟨j,Or.inr g⟩

theorem Key.reason (f : Key p ls s i b) :
    ∃ u ∈ ls, ∃ a, m.stream.member p a ∧ u.select a b := by
  induction ls generalizing s with
  | nil => exact False.elim f
  | cons u us ih =>
    rcases f with ⟨r,a,h,_,e⟩|g
    · exact ⟨u,List.mem_cons_self,a,⟨r,h⟩,e⟩
    · obtain ⟨v,hv,h⟩ := ih g
      exact ⟨v,List.mem_cons_of_mem u hv,h⟩
end
end SIT.Sharp.Slots

import Bridge.NodeLibrary
import Bridge.CertFacts
import Bridge.DataRaw

/-! # All encountered guard vertices are visible in a marked row -/
namespace SIT.Sharp.Recast.Node.Bind
variable [View]
open Grammar Words FragLengthGraph Build
noncomputable section
variable {m : World} {p a b c B q : m.R.Word} {d : Nat} {W : List Nat}
    {u : Data p d W} {ρ : Nat → m.R.Word} {r t : Tree} {j : Nat}

def Tree.flag : Tree → Bool
  | .input _ | .lit _ => false
  | _ => true

def Tree.ok : Tree → Bool
  | .input _ | .lit _ | .fixed _ => true
  | .one d a => decide (d ∈ formTags) && decide (slots d = [a.flag]) && a.ok
  | .two d a b => decide (d ∈ formTags) && decide (slots d = [a.flag,b.flag]) && a.ok && b.ok
  | .three d a b c => decide (d ∈ formTags) && decide (slots d = [a.flag,b.flag,c.flag]) &&
      a.ok && b.ok && c.ok

omit [View] in
theorem check (h : t ∈ patterns) : t.ok ∧ t.flag := by
  simp only [patterns,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

def Kind (v : Bool) (a : m.R.Word) := if v then tallies.form m a else a.isName

omit [View] in
theorem kind (h : t.ok) (g : ∀ j ∈ t.used, (ρ j).isName) : Kind t.flag (t.eval ρ) := by
  induction t with
  | input j => exact g _ (List.mem_singleton.mpr rfl)
  | lit j => exact FragWord.Word.var_name m.ind m.R j
  | fixed A => exact tallies.form_word _
  | one d a ih =>
    simp only [Tree.ok,Bool.and_eq_true,decide_eq_true_eq] at h
    apply (Tallies.tag_form_iff (T:=tallies) (m:=m) d h.1.1).mpr
    rw [h.1.2]
    exact Args.single (ih h.2 g)
  | two d a b ih jh =>
    simp only [Tree.ok,Bool.and_eq_true,decide_eq_true_eq] at h
    simp only [Tree.used,List.forall_mem_append] at g
    apply (Tallies.tag_form_iff (T:=tallies) (m:=m) d h.1.1.1).mpr
    rw [h.1.1.2]
    exact Args.pair (ih h.1.2 g.1) (jh h.2 g.2)
  | three d a b c ih jh kh =>
    simp only [Tree.ok,Bool.and_eq_true,decide_eq_true_eq] at h
    simp only [Tree.used,List.forall_mem_append] at g
    apply (Tallies.tag_form_iff (T:=tallies) (m:=m) d h.1.1.1.1).mpr
    rw [h.1.1.1.2]
    exact Args.triple (ih h.1.1.2 g.1.1) (jh h.1.2 g.1.2) (kh h.2 g.2)

/-- Every *formula* below this word is marked. -/
def Full (p : m.R.Word) (d : Nat) (a : m.R.Word) :=
  ∀ {s b}, Mark.pick s a b → Mark.marked lengthF p d b

omit [View] in
theorem Full.head (h : Full p d a) : Mark.marked lengthF p d a := h (s:=[]) rfl

omit [View] in
theorem Full.next {i : Bool} (h : Full p d a) (e : Mark.child i a b) : Full p d b :=
  fun {s _} g => h (s:=i::s) ⟨b,e,g⟩

def Seen (p : m.R.Word) (d : Nat) (v : Bool) (a : m.R.Word) :=
  v → Full p d a

variable {v w z : Bool} {r₀ : Tok}

omit [View] in
theorem Seen.name : Seen p d false a := fun f => by contradiction

omit [View] in
theorem Seen.one (e : slots r₀ = [v]) (ha : Kind v a)
    (h : Full p d (m.R.word [r₀] ⋄ a)) : Seen p d v a := by
  cases r₀ <;> simp [slots] at e <;> subst v
  · exact Seen.name
  exact fun _ => h.next (Mark.neg_child ha)

omit [View] in
theorem Seen.two (e : slots r₀ = [v,w]) (ha : Kind v a) (hb : Kind w b)
    (h : Full p d (m.R.word [r₀] ⋄ a ⋄ b)) : Seen p d v a ∧ Seen p d w b := by
  cases r₀ <;> simp [slots] at e <;> obtain ⟨rfl,rfl⟩ := e
  all_goals try exact ⟨Seen.name,Seen.name⟩
  case imp => exact ⟨fun _ => h.next (Mark.imp_child ha hb false),
    fun _ => h.next (Mark.imp_child ha hb true)⟩
  case iff => exact ⟨fun _ => h.next (Mark.iff_child ha hb false),
    fun _ => h.next (Mark.iff_child ha hb true)⟩
  case all => exact ⟨Seen.name,fun _ => h.next (Mark.all_child ha hb)⟩

omit [View] in
theorem Seen.three (e : slots r₀ = [v,w,z]) (ha : Kind v a) (hb : Kind w b) (hc : Kind z c)
    (h : Full p d (m.R.word [r₀] ⋄ a ⋄ b ⋄ c)) :
    Seen p d v a ∧ Seen p d w b ∧ Seen p d z c := by
  cases r₀ <;> simp [slots] at e <;> obtain ⟨rfl,rfl,rfl⟩ := e
  all_goals try exact ⟨Seen.name,Seen.name,Seen.name⟩
  exact ⟨Seen.name,Seen.name,fun _ => h.next (Mark.bd_child ha hb hc)⟩

end
end SIT.Sharp.Recast.Node.Bind

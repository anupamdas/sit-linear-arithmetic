import SIT.SharpAxiomScripts

/-!
# Every literal descendant required by an axiom diagram is retained

The induction is only on the finite schematic term. A formula leaf can
be one edge beyond the marking radius, since immediate children are
retained. No analogous requirement is imposed on unary variable names.
-/
namespace SIT.Sharp.Axiom.Term
open Grammar Words FragLengthGraph Mark
noncomputable section
variable {m : World} {p a b c : m.R.Word} {ρ : Env m} {r i : Term}
    {k j : Nat} {d : Tok} {u v w : Bool}

def Kind (u : Bool) (a : m.R.Word) : Prop := if u then tallies.form m a else a.isName

theorem kind (g : r.valid) (s : r.checks ρ) : Kind r.flag (r.eval ρ) := by
  induction r with
  | name | arg => exact s
  | matrix => exact s.1
  | lit i => exact FragWord.Word.var_name m.ind m.R i
  | one d a ih =>
    simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at g
    obtain ⟨⟨hd,e⟩,ga⟩ := g
    apply (Tallies.tag_form_iff (T := tallies) (m := m) d hd).mpr
    rw [e]
    exact Args.single (ih ga s)
  | two d a b ih jh =>
    simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at g
    obtain ⟨⟨⟨hd,e⟩,ga⟩,gb⟩ := g
    apply (Tallies.tag_form_iff (T := tallies) (m := m) d hd).mpr
    rw [e]
    exact Args.pair (ih ga s.1) (jh gb s.2)
  | three d a b c ih jh kh =>
    simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at g
    obtain ⟨⟨⟨⟨hd,e⟩,ga⟩,gb⟩,gc⟩ := g
    apply (Tallies.tag_form_iff (T := tallies) (m := m) d hd).mpr
    rw [e,assoc]
    exact Args.triple (ih ga s.1) (jh gb s.2.1) (kh gc s.2.2)

def Seen (p : m.R.Word) (k j : Nat) (u : Bool) (a : m.R.Word) : Prop :=
  u → Mark.base p j a ∧ retained lengthF p k a

theorem Seen.next (h : Mark.base p j a) (le : j ≤ k) {i : Bool} (e : child i a b) :
    Seen p k (j+1) true b :=
  fun _ => ⟨base_child h e,Or.inr ⟨a,Or.inl (base_more h le),i,e⟩⟩

theorem Seen.name : Seen p k j false a := fun f => by contradiction

theorem Seen.one (e : slots d = [u]) (ha : Kind u a)
    (h : Mark.base p j (m.R.word [d] ⋄ a)) (le : j ≤ k) :
    Seen p k (j+1) u a := by
  cases d <;> simp [slots] at e <;> subst u
  · exact Seen.name
  exact Seen.next h le (neg_child ha)

theorem Seen.two (e : slots d = [u,v]) (ha : Kind u a) (hb : Kind v b)
    (h : Mark.base p j (m.R.word [d] ⋄ a ⋄ b)) (le : j ≤ k) :
    Seen p k (j+1) u a ∧ Seen p k (j+1) v b := by
  cases d <;> simp [slots] at e <;> obtain ⟨rfl,rfl⟩ := e
  all_goals try exact ⟨Seen.name,Seen.name⟩
  case imp => exact ⟨Seen.next h le (imp_child ha hb false),Seen.next h le (imp_child ha hb true)⟩
  case iff => exact ⟨Seen.next h le (iff_child ha hb false),Seen.next h le (iff_child ha hb true)⟩
  case all => exact ⟨Seen.name,Seen.next h le (all_child ha hb)⟩

theorem Seen.three (e : slots d = [u,v,w]) (ha : Kind u a) (hb : Kind v b) (hc : Kind w c)
    (h : Mark.base p j (m.R.word [d] ⋄ (a ⋄ b) ⋄ c)) (le : j ≤ k) :
    Seen p k (j+1) u a ∧ Seen p k (j+1) v b ∧ Seen p k (j+1) w c := by
  rw [assoc] at h
  cases d <;> simp [slots] at e <;> obtain ⟨rfl,rfl,rfl⟩ := e
  all_goals try exact ⟨Seen.name,Seen.name,Seen.name⟩
  exact ⟨Seen.name,Seen.name,Seen.next h le (bd_child ha hb hc)⟩

def Site (p : m.R.Word) (k : Nat) (ρ : Env m) (r : Term) :=
  Kind r.flag (r.eval ρ) ∧
    (r.flag → retained lengthF p k (r.eval ρ)) ∧
    (0 < r.level → Mark.base p k (r.eval ρ))

theorem site_self (g : r.valid) (s : r.checks ρ) (room : j + r.level ≤ k+1)
    (e : Seen p k j r.flag (r.eval ρ)) :
    Site p k ρ r ∧ Inside (r.eval ρ) (r.eval ρ) := by
  refine ⟨⟨kind g s,fun hr => (e hr).2,?_⟩,Inside.refl _⟩
  intro pos
  have hf : r.flag := by cases r <;> simp_all only [level,flag,Nat.lt_irrefl]
  exact base_more (e hf).1 (by omega)

theorem descend (g : r.valid) (s : r.checks ρ) (room : j + r.level ≤ k+1)
    (e : Seen p k j r.flag (r.eval ρ)) (hr : i ∈ r.subs) :
    Site p k ρ i ∧ Inside (i.eval ρ) (r.eval ρ) := by
  induction r generalizing j with
  | name | lit | arg | matrix =>
    simp only [subs,List.mem_singleton] at hr
    subst i
    exact site_self g s room e
  | one d a ih =>
    rw [subs,List.mem_cons] at hr
    rcases hr with rfl|hr
    · exact site_self g s room e
    simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at g
    obtain ⟨⟨_,ds⟩,ga⟩ := g
    rw [level] at room
    have z := Seen.one (k := k) ds (kind ga s) (e rfl).1 (by omega)
    have r' : j+1+a.level ≤ k+1 := by omega
    obtain ⟨f,hf⟩ := ih ga s r' z hr
    exact ⟨f,hf.trans (Inside.right (m := m) _ _)⟩
  | two d a b ih jh =>
    rw [subs,List.mem_cons,List.mem_append] at hr
    rcases hr with rfl|hr
    · exact site_self g s room e
    simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at g
    obtain ⟨⟨⟨_,ds⟩,ga⟩,gb⟩ := g
    rw [level] at room
    obtain ⟨ua,vb⟩ := Seen.two ds (kind ga s.1) (kind gb s.2) (e rfl).1 (k := k) (by omega)
    have tail := Inside.right (m := m) (m.R.word [d]) (a.eval ρ ⋄ b.eval ρ)
    rcases hr with hr|hr
    · have r' : j+1+a.level ≤ k+1 := by omega
      obtain ⟨f,hf⟩ := ih ga s.1 r' ua hr
      exact ⟨f,(hf.trans (Inside.left (m := m) _ _)).trans tail⟩
    · have r' : j+1+b.level ≤ k+1 := by omega
      obtain ⟨f,hf⟩ := jh gb s.2 r' vb hr
      exact ⟨f,(hf.trans (Inside.right (m := m) _ _)).trans tail⟩
  | three d a b c ih jh kh =>
    simp only [subs,List.mem_cons,List.mem_append] at hr
    rcases hr with rfl|hr
    · exact site_self g s room e
    simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at g
    obtain ⟨⟨⟨⟨_,ds⟩,ga⟩,gb⟩,gc⟩ := g
    rw [level] at room
    obtain ⟨ua,vb,wc⟩ := Seen.three ds (kind ga s.1) (kind gb s.2.1) (kind gc s.2.2) (e rfl).1 (k := k) (by omega)
    have tail := Inside.right (m := m) (m.R.word [d]) ((a.eval ρ ⋄ b.eval ρ) ⋄ c.eval ρ)
    have pair := (Inside.left (m := m) _ _).trans tail
    rcases hr with (hr|hr)|hr
    · have r' : j+1+a.level ≤ k+1 := by omega
      obtain ⟨f,hf⟩ := ih ga s.1 r' ua hr
      exact ⟨f,(hf.trans (Inside.left (m := m) _ _)).trans pair⟩
    · have r' : j+1+b.level ≤ k+1 := by omega
      obtain ⟨f,hf⟩ := jh gb s.2.1 r' vb hr
      exact ⟨f,(hf.trans (Inside.right (m := m) _ _)).trans pair⟩
    · have r' : j+1+c.level ≤ k+1 := by omega
      obtain ⟨f,hf⟩ := kh gc s.2.2 r' wc hr
      exact ⟨f,(hf.trans (Inside.right (m := m) _ _)).trans tail⟩




theorem sites {s : Scheme} (hg : s.good) (h : s.root.checks ρ)
    (depth : 8 ≤ k) (line : m.stream.member p (s.root.eval ρ)) :
    ∀ i ∈ s.root.subs, Site p k ρ i ∧ Inside (i.eval ρ) (s.root.eval ρ) :=
  fun _ hr => descend (j := 0) hg.1 h (by have := hg.2.2.1; omega)
    (fun _ => ⟨root _ line,line_retained _ _ line⟩) hr

end
end SIT.Sharp.Axiom.Term

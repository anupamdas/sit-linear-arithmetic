import Bridge.ReplayWidth
import Bridge.ReplayReader
import Bridge.NamePlan
import Bridge.DataRaw
import Bridge.Select

/-! # Literal blocks indexed by actual source lines -/
namespace SIT.Sharp.Recast.Padded
open Sharp.Padded
variable [View]
open FragDef Semantics Grammar Chronological
open Names (wrappedWord certificate truth)
noncomputable section

variable {m : World} {p b r a v w x y : m.R.Word} {W : List Nat} {d k : Nat}
    {R : Rows m} {Γ : Ctx m.D}

structure AxKit (b : m.R.Word) (u : Build.Data p d W) (k : Nat) (R : Rows m) : Prop where
  fits : Fits p k R
  unique : Unique p R
  proof : ∀ {r a}, m.stream.segment p r a → Chronological.Axiom a →
    ∃ w, R r a w ∧ Delivers b (fun _ => False) (u.lifted a) w

structure Certificates (b : m.R.Word) (u : Build.Data p d W) : Prop where
  form : ∀ a, m.stream.member p a → m.stream.member b (Node.line Node.isForm.body (u.term a))
  name : ∀ x y, m.stream.member p (m.R.word [.all] ⋄ x ⋄ y) → x.isName → ∀ v, u.name x v →
    m.stream.member b (certificate (truth (x = m.R.word [.v])) v)

variable (u : Build.Data p d W) (g : Binary.Programs W)

def major : Rows m := fun _ a w =>
  (∃ x y, Pair p a x y ∧ w = g.cache (u.raw x) (u.raw y)) ∨
  ((¬ ∃ x y, Pair p a x y) ∧ w = m.stream.empty)

def general (x y w : m.R.Word) :=
  ∃ v, u.name x (wrappedWord W v) ∧ w = g.gen (truth (x = m.R.word [.v])) v (u.raw y)

def first (R : Rows m) : Rows m := fun r a w =>
  (Chronological.Axiom a ∧ R r a w) ∨ (∃ x y, Gen r a x y ∧ general u g x y w) ∨
    (Apply r a ∧ w = u.lifted a ⋄ m.stream.sep)

theorem major_unique (hp : ValidPrefix p) : Unique p (major u g) := by
  intro r a _ v w hv hw
  rcases hv with ⟨x,y,pair,rfl⟩|⟨none,rfl⟩ <;> rcases hw with ⟨z,t,h,rfl⟩|⟨no,rfl⟩
  · obtain ⟨rfl,rfl⟩ := pair.unique hp h
    rfl
  · exact (no ⟨x,y,pair⟩).elim
  · exact (none ⟨z,t,h⟩).elim
  · rfl

theorem first_unique (uniq : Unique p R) : Unique p (first u g R) := by
  intro r a seg v w hv hw
  rcases hv with ⟨ax,z⟩|⟨x,y,ge,i,hi,rfl⟩|⟨ap,rfl⟩ <;>
    rcases hw with ⟨bx,t⟩|⟨x',y',ge',j,hj,rfl⟩|⟨ap',rfl⟩
  · exact uniq seg z t
  · exact (ge'.1 ax).elim
  · exact (ap'.1 ax).elim
  · exact (ge.1 bx).elim
  · obtain ⟨rfl,rfl⟩ := ge.unique ge'
    cases (show i=j from m.stream.leftCancel (Names.Graph.unique u.names hi hj))
    rfl
  · exact (ap'.2 ⟨x,y,ge⟩).elim
  · exact (ap.1 bx).elim
  · exact (ap.2 ⟨x',y',ge'⟩).elim
  · rfl

omit [View] in
theorem gen_member (s : m.stream.segment p r a) (h : Gen r a x y) :
    m.stream.member p y := member_extend (before s) h.2.2.1

theorem name_raw (s : m.stream.segment p r a) (h : Gen r a x y) :
    ∃ v, u.name x (wrappedWord W v) ∧ tallies.form m v := by
  have e := h.2.2.2
  have occurs : FragCheck.Pattern.Occurs m.stream x a :=
    ⟨m.R.word [.all],y,e⟩
  have le := m.R.trans (Slots.size_le_of_occurs occurs)
    (m.R.trans (Slots.size_le_of_occurs (a := p) (b := a)
      (by obtain ⟨t,g⟩ := s.2.2; rw [m.stream.assoc,m.stream.assoc] at g; exact ⟨_,_,g⟩))
      (size_bound p))
  obtain ⟨t,i,ix,bd,ht⟩ := Names.Graph.total u.names W h.2.1 le u.nameBound
  obtain ⟨v,hv⟩ := Names.Raw.total u.names W bd
  exact ⟨v,⟨i,ix,bd,hv⟩,(hv.valid u.names bd).1⟩

theorem pair_term (hp : ValidPrefix p) (ha : m.stream.member p a) (h : Pair p a x y) :
    u.term a = Binary.combine W .imp (wrappedWord W (u.raw x)) (wrappedWord W (u.raw y)) := by
  rw [← h.2.2] at ha ⊢
  rw [u.term_imp (form_of_member hp h.1) (form_of_member hp h.2.1) ha,
    u.term_wrap (Mark.line_retained _ d h.1),u.term_wrap (Mark.line_retained _ d h.2.1)]

theorem gen_term (hp : ValidPrefix p) (s : m.stream.segment p r a)
    (h : Gen r a x y) (hx : u.name x (wrappedWord W v)) :
    u.term a = Binary.combine W .all (wrappedWord W v) (wrappedWord W (u.raw y)) := by
  have hy := gen_member s h
  have ha : m.stream.member p a := ⟨r,s⟩
  rw [h.2.2.2] at ha ⊢
  rw [u.term_all h.2.1 (form_of_member hp hy) ha hx,u.term_wrap (Mark.line_retained _ d hy)]

end
end SIT.Sharp.Recast.Padded

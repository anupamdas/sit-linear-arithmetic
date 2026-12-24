import Rank.Assemble

/-!
# The canonical tapes give an accepting parse on every formula
-/

namespace Rank.Print

open SIT SIT.FragBuss SIT.FragDef SIT.Semantics SIT.Words Blocks.Parser Blocks.Plain Rank.Engine
open scoped SIT.Sharp
noncomputable section
variable {m : Engine} {h : m.Upper} {w v x y z a b p : Text h} {i j k d n : m.X} {s u t : m.Pos} {r : m.Page} {c : Channel} {U : Theory} {d : Tok} {R : Rating h U}


/-- Actual numbers of the model. The dependence on k is finite and
standard. No assumption about the number of heads of the input. -/
structure Ideal {m : Engine} {h : m.Upper} {U : Theory} (R : Rating h U) (w : Text h) where
  tape : Bool → ℕ → m.X
  bound : ∀ e k, m.R.len (tape e k) ≤ size w
  spec : ∀ e k, k ≤ U.level → ∀ i, i < size w → (Sharp.Bit m.R (tape e k) i ↔
    ∃ x, Sharp.Slice w i x ∧ Formed x ∧ R.val x e k)

theorem Rating.ideal (R : Rating h U) (w : Text h) : Nonempty (Ideal R w) := by
  have f : ∀ e k, ∃ t, m.R.len t ≤ size w ∧
      (k ≤ U.level → ∀ i, i < size w → (Sharp.Bit m.R t i ↔
      ∃ x, Sharp.Slice w i x ∧ Formed x ∧ R.val x e k)) := by
    intro e k
    by_cases l : k ≤ U.level
    · obtain ⟨t,b,d⟩ := R.bits w e k l
      exact ⟨t,b,fun _ => d⟩
    · exact ⟨0,by rw [lzero]; exact nn _,fun h => (l h).elim⟩
  choose t b d using f
  exact ⟨⟨t,b,d⟩⟩

namespace Ideal
variable (P : Ideal R w)

def agrees (r : m.Page) (i : m.X) : Prop :=
  r.flags U i (fun e k => Sharp.Bit m.R (P.tape e k) i)

theorem scan {A : Type} [Variables m A] (r : m.Page) {f : A → m.X} (j : m.Local f) :
    m.Scan (fun a => P.agrees r (f a)) := by
  simp only [agrees,Region.flags,allL,liff,Region.flag,bitL]
  apply Scan.every
  intro k _
  apply Scan.every
  intro e _
  exact ((Local.fixed _).bit j).iff ((Local.fixed _).bit j)

theorem on_formula (r : m.Page) (a : At w s x) (f : Formed x) :
    P.agrees r s.start ↔ r.flags U s.start (R.val x) := by
  apply flags_congr
  intro e k l
  have u : s.start < s.stop := a.nonempty_iff.mpr f.1.1.ne
  rw [P.spec e k l _ (u.trans_le a.bound)]
  constructor
  · rintro ⟨y,q,t,z⟩
    rw [root_unique a.sub q f.1 t.1]
    exact z
  · exact fun v => ⟨x,a.sub,f,v⟩

theorem off_head (g : Block w r) (u : i < size w)
    (q : ¬(Span.mk (L := m.lang) i j).head r.p) :
    P.agrees r i ↔ r.blank U i := by
  apply flags_congr
  intro e k l
  rw [P.spec e k l _ u,falseL,iff_false]
  rintro ⟨x,a,f,_⟩
  have t : At w ⟨i,i+size x⟩ x := ⟨a,rfl⟩
  exact q (t.head_iff g f.1 j)

theorem agrees_all (l : ∀ e k, k ≤ U.level → r.state e k = P.tape e k) (i : m.X) :
    P.agrees r i := by
  rw [agrees,flags]
  intro e k b
  rw [Region.flag,l e k b,bitL]

theorem valid (g : Block w r) (a : At w s x) (b : In s r)
    (f : Formed x) (l : ∀ e k, k ≤ U.level → r.state e k = P.tape e k) :
    r.parsed U s := by
  have correct := P.agrees_all l
  rw [parsed g a,g.form_iff a b f.1.1.clean]
  refine ⟨f.1,?_⟩
  intro i z u
  rw [node]
  constructor
  · intro e
    obtain ⟨j,d,y,q,t⟩ := g.subtree a f z u e
    have v : In ⟨i,j⟩ r := (show Within ⟨i,j⟩ s from ⟨z,d⟩).trans b
    have p : Later R r w ⟨i,j⟩ :=
      fun {_ _} _ _ k f => (P.on_formula r k f).mp (correct _)
    exact ⟨j,by rw [g.eq]; exact q.cap,d,q.le,(g.form_iff q v t.1.1.clean).mpr t.1,
      p.assemble g q v t ((P.on_formula r q t).mp (correct _))⟩
  · exact fun n => (P.off_head g (u.trans_le a.bound) n).mp (correct _)

end Ideal


end
end Rank.Print


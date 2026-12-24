import Rank.AxiomImages

/-!
# The ordinary proof fragment for every schematic axiom
-/

namespace Rank.Warp

open SIT SIT.FragBuss SIT.FragDef SIT.Semantics SIT.Words Blocks.Parser Blocks.Plain Rank.Engine Rank.Print
open scoped SIT.Sharp
noncomputable section
variable {m : Engine} [Engine.Wide m] {w v a b c d u x y z p q t : T m} {i j k l n e s : m.X} {A B : Fm} {δ : Tok} {D : Job m}

namespace Job
open Sharp.Recast.Axiom (Env Scheme)
open FragLengthGraph (lengthF)
variable {ρ : Env (W0 m)} {t : Sharp.Recast.Axiom.Term} {s : Scheme}

open Sharp.Recast.Axiom.Term (valid opaqueBody eval)

theorem links (g : t.valid) (o : t.opaqueBody) (h : t.checks ρ)
    (b : size (t.eval ρ) ≤ D.n) :
    D.Link t.flag (t.eval ρ) (t.eval (D.image ρ)) := by
  induction t with
  | name i =>
    have l : (ρ (.name i)).isName := h
    exact ⟨l,rfl,D.renamed l b⟩
  | arg i =>
    have l : Formed (ρ (.arg i)) := h
    exact ⟨l,Same.refl (D.translated l b)⟩
  | matrix =>
    have l : Formed (ρ .matrix) := h.1
    exact ⟨l,Same.refl (D.translated l b)⟩
  | lit i =>
    have v : i ≤ 4 := of_decide_eq_true g
    exact ⟨letter_name m i,(D.p.special v).symm,D.name _⟩
  | one d x ih =>
    simp only [Sharp.Recast.Axiom.Term.valid,Bool.and_eq_true,decide_eq_true_eq] at g
    obtain ⟨⟨_,e⟩,t⟩ := g
    rw [Sharp.Recast.Axiom.Term.eval,cat] at b
    exact slot1 e (ih t o h (le_add_self.trans b))
  | two d x y ih jh =>
    simp only [Sharp.Recast.Axiom.Term.valid,opaqueBody,Bool.and_eq_true,decide_eq_true_eq] at g o
    obtain ⟨⟨⟨_,e⟩,a⟩,c⟩ := g
    rw [Sharp.Recast.Axiom.Term.eval,cat,cat] at b
    exact slot2 e (ih a o.1 h.1 (le_self_add.trans (le_add_self.trans b)))
      (jh c o.2 h.2 (le_add_self.trans (le_add_self.trans b)))
  | three d x y z ih jh kh =>
    simp only [Sharp.Recast.Axiom.Term.valid,opaqueBody,Bool.and_eq_true,decide_eq_true_eq] at g o
    obtain ⟨⟨⟨⟨_,e⟩,a⟩,c⟩,k⟩ := g
    obtain ⟨⟨⟨ax,ay⟩,az⟩,q⟩ := o
    rw [Sharp.Recast.Axiom.Term.eval,cat,cat,cat] at b
    refine slot3 e (ih a ax h.1 (le_self_add.trans (le_self_add.trans (le_add_self.trans b))))
      (jh c ay h.2.1 (le_add_self.trans (le_self_add.trans (le_add_self.trans b))))
      (kh k az h.2.2 (le_add_self.trans (le_add_self.trans b))) ?_
    intro d
    have u := q.resolve_left (not_not.mpr d)
    subst z; rfl

theorem paid_scheme (f : GuardRoom D.p lengthF) (g : s.good) (o : s.root.opaqueBody)
    (h : s.root.checks ρ) (e : s.sep ρ) (b : size (s.root.eval ρ) ≤ D.n) :
    D.Paid (D.p.U (s.root.eval ρ)) := by
  have d := links g.1 o h b
  rw [g.2.1,Link] at d
  exact d.2.flip.take (.ax d.2.right (reassembled f g h e))

end Job

end
end Rank.Warp


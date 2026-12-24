import Bridge.AxiomSites
import Bridge.DataRead

/-!
# Reading the constructor equations of a literal diagram

Build.node_unique checks equality with the printed arithmetic
description over the same child predicates. It uses uniqueness of
both the name graph and the actual description table.
-/
namespace SIT.Sharp.Recast.Axiom
variable [View]
open Grammar Words Build Node
open QNames (headers)
noncomputable section
variable {m : World} {p : m.R.Word} {k : Nat} {W : List Nat}
    {u : Data p k W} {ρ f : Env m} {a b c : Term} {d : Tok}

def Known (u : Data p k W) (ρ f : Env m) (a : Term) :=
  input u.name u.get a.flag (a.eval ρ) (m.R.word (headers W) ⋄ f a) ∧
  (0 < a.level → node (layout W) u.name u.get (a.eval ρ) (m.R.word (headers W) ⋄ f a))

omit [View] in
private theorem slot_eq (d : Tok) : FragScan.Grammar.slots d = slots d := by
  cases d <;> rfl

private theorem last {i : Bool} {x y : m.R.Word} (h : input u.name u.get i x y) :
    parts (layout W) u.name u.get d [i] x (m.R.word ((layout W).pre d 0) ⋄ y) :=
  ⟨x,m.stream.empty,(rightId x).symm,y,m.stream.empty,by rw [rightId]; rfl,h,rfl,rfl⟩

theorem get1 (hv : (Term.one d a).valid) (root : Known u ρ f (.one d a))
    (ha : Known u ρ f a) :
    m.R.word (headers W) ⋄ f (.one d a) = Syntax.printed f (wrapped W (raw1 d a)) := by
  simp only [Term.valid,Bool.and_eq_true,decide_eq_true_eq] at hv
  have top := root.2 (Nat.succ_pos _)
  apply node_unique (N := u.name) (T := u.get) (L := layout W) (Names.Graph.functional u.names W) u.single top
  refine ⟨d,hv.1.1,_,_,rfl,
    print1 (m := m.target) hasWords W f d (by rw [slot_eq,hv.1.2]; rfl) a,?_⟩
  rw [hv.1.2]
  exact last ha.1

theorem get2 (hv : (Term.two d a b).valid) (root : Known u ρ f (.two d a b))
    (ha : Known u ρ f a) (hb : Known u ρ f b) :
    m.R.word (headers W) ⋄ f (.two d a b) = Syntax.printed f (wrapped W (raw2 d a b)) := by
  simp only [Term.valid,Bool.and_eq_true,decide_eq_true_eq] at hv
  have top := root.2 (Nat.succ_pos _)
  apply node_unique (N := u.name) (T := u.get) (L := layout W) (Names.Graph.functional u.names W) u.single top
  refine ⟨d,hv.1.1.1,_,_,rfl,
    print2 (m := m.target) hasWords W f d (by rw [slot_eq,hv.1.1.2]; rfl) a b,?_⟩
  rw [hv.1.1.2]
  exact ⟨_,_,rfl,_,_,rfl,ha.1,last hb.1⟩

theorem get3 (hv : (Term.three d a b c).valid) (root : Known u ρ f (.three d a b c))
    (ha : Known u ρ f a) (hb : Known u ρ f b) (hc : Known u ρ f c) :
    m.R.word (headers W) ⋄ f (.three d a b c) = Syntax.printed f (wrapped W (raw3 d a b c)) := by
  simp only [Term.valid,Bool.and_eq_true,decide_eq_true_eq] at hv
  have top := root.2 (Nat.succ_pos _)
  rw [Term.eval,assoc] at top
  apply node_unique (N := u.name) (T := u.get) (L := layout W) (Names.Graph.functional u.names W) u.single top
  refine ⟨d,hv.1.1.1.1,_,_,rfl,
    print3 (m := m.target) hasWords W f d (by rw [slot_eq,hv.1.1.1.2]; rfl) a b c,?_⟩
  rw [hv.1.1.1.2]
  exact ⟨_,_,rfl,_,_,rfl,ha.1,_,_,rfl,_,_,rfl,hb.1,last hc.1⟩

theorem print_star {s : Scheme} (hg : s.good) (hr : Known u ρ f s.root) :
    Syntax.printed f (s.star.subst (SIT.pass W 0)) = u.lifted (s.root.eval ρ) := by
  have inp := hr.1
  rw [input,if_pos hg.2.1] at inp
  rw [Data.lifted,u.term_eq inp.2]
  unfold Syntax.printed
  rw [Scheme.star,Form.subst,Form.subst,Form.subst,Form.subst_embed,
    FragModal.Model.print,FragModal.Model.print,print_pass hasWords]
  simp only [FragModal.Replay.liftPattern,FragModal.Model.print,FragModal.Model.print_embed]
  rfl

end
end SIT.Sharp.Recast.Axiom

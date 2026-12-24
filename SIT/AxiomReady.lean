import SIT.AxiomNodes
import SIT.NameBlocks
import SIT.CertDef

/-!
# Supplying every premise of an ordinary axiom frame

Induction on the fixed standard frame chooses a single ordinary proof
budget. Local equations use the input table and the leaf certificates
come either from its existing prefix or from a short name proof.
-/
namespace SIT.AxiomFrame.Term
open Form Scan Words Stable OrdinaryH WordReplay
open Param (Model)
open Scan.Grammar (counts)
open NodeLayout (Data)
open NameDescriptions (headers)
open NodeEquation (available1 available2 available3)

private theorem increase {m : Model} {q a x : m.R.Word} {D E : Nat}
    (h : Available (labels m) D q a x) (e : D ≤ E) :
    Available (labels m) E q a x := fun _ p g => (h _ p g).raise e

private theorem root_in (r : Term) : r ∈ r.subs := by
  cases r <;> simp [subs]

theorem ready {W : List Nat} {V : Nat} (vc : VarCert.Case W V) (hw : 0 ∉ W)
    (r : Term) (hv : r.valid) (C : Nat) :
    ∃ D, ∀ {m : Model} {k : Nat} {A : Fm} {p t q a : m.R.Word} (h : Data W k A p t)
      {ρ f : Env m}, NodeCert.Certified t q → (∀ i, counts.form m (f i)) →
      (∀ i, m.M.le (f i).scale (power m (ModelMark.weight m a) (C+1))) →
      r.checks ρ → (∀ i ∈ r.subs, Known h ρ f i ∧
        m.M.le (i.eval ρ).scale (ModelMark.weight m a)) →
      ∀ B ∈ r.ps, Available (labels m) D q a (print f (B.subst (pass W 0))) := by
  induction r with
  | name i =>
    refine ⟨V,?_⟩
    intro m k A p t q a h ρ f _ _ _ hc hs B hb
    obtain ⟨known,le⟩ := hs _ (root_in _)
    rw [ps,List.mem_singleton] at hb
    subst B
    exact NameBlocks.typed (i := name i) (v := ρ (.name i)) (n := h.cap)
      vc known.1 ⟨hc,by simp⟩ le (Nat.le_refl _)
  | lit i =>
    obtain ⟨D,r⟩ := NameBlocks.literal (P := Term) hw i
    refine ⟨D,?_⟩
    intro m k A p t q a h ρ f _ _ _ _ hs B hb
    obtain ⟨known,le⟩ := hs _ (root_in _)
    rw [ps,List.mem_singleton] at hb
    subst B
    exact r (n := h.cap) (i := lit i) known.1 le (Nat.le_refl _)
  | arg i =>
    refine ⟨0,?_⟩
    intro m k A p t q a h ρ f cert _ _ _ hs B hb
    have known := (hs _ (root_in _)).1
    rw [ps,List.mem_singleton] at hb
    subst B
    rw [NameBlocks.print_leaf]
    exact Available.earlier (cert _ _ known.1 _ (.inl rfl)) 0 _
  | matrix =>
    refine ⟨0,?_⟩
    intro m k A p t q a h ρ f cert _ _ hc hs B hb
    have known := (hs _ (root_in _)).1
    simp only [ps,List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl|rfl
    · rw [NameBlocks.print_leaf]
      exact Available.earlier (cert _ _ known.1 _ (.inr (.inl ⟨hc.2.1,rfl⟩))) 0 _
    · rw [NameBlocks.print_leaf]
      exact Available.earlier (cert _ _ known.1 _ (.inr (.inr ⟨hc.2.2,rfl⟩))) 0 _
  | one d x ih =>
    have g := hv
    simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at g
    obtain ⟨D,r⟩ := available1 W d (by rw [g.1.2]; rfl) (.one d x) x C
    obtain ⟨E,u⟩ := ih g.2
    refine ⟨D+E,?_⟩
    intro m k A p t q a h ρ f cert hf hl hc hs
    simp only [subs,List.forall_mem_cons] at hs
    simp only [ps,List.forall_mem_cons]
    have e := get1 hv hs.1.1 (hs.2 _ (root_in _)).1
    exact ⟨increase (r hf hl e) (by omega),fun _ hb =>
      increase (u h cert hf hl hc hs.2 _ hb) (by omega)⟩
  | two d x y ix iy =>
    have g := hv
    simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at g
    obtain ⟨D,r⟩ := available2 W d (by rw [g.1.1.2]; rfl) (.two d x y) x y C
    obtain ⟨E,u⟩ := ix g.1.2
    obtain ⟨G,v⟩ := iy g.2
    refine ⟨D+E+G,?_⟩
    intro m k A p t q a h ρ f cert hf hl hc hs
    simp only [subs,List.forall_mem_cons,List.forall_mem_append] at hs
    simp only [ps,List.forall_mem_cons,List.forall_mem_append]
    have e := get2 hv hs.1.1 (hs.2.1 _ (root_in _)).1 (hs.2.2 _ (root_in _)).1
    exact ⟨increase (r hf hl e) (by omega),
      fun _ hb => increase (u h cert hf hl hc.1 hs.2.1 _ hb) (by omega),
      fun _ hb => increase (v h cert hf hl hc.2 hs.2.2 _ hb) (by omega)⟩
  | three d x y z ix iy iz =>
    have g := hv
    simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at g
    obtain ⟨D,r⟩ := available3 W d (by rw [g.1.1.1.2]; rfl) (.three d x y z) x y z C
    obtain ⟨E,u⟩ := ix g.1.1.2
    obtain ⟨G,v⟩ := iy g.1.2
    obtain ⟨J,w⟩ := iz g.2
    refine ⟨D+E+G+J,?_⟩
    intro m k A p t q a h ρ f cert hf hl hc hs
    simp only [subs,List.forall_mem_cons,List.forall_mem_append] at hs
    simp only [ps,List.forall_mem_cons,List.forall_mem_append]
    have e := get3 hv hs.1.1 (hs.2.1.1 _ (root_in _)).1 (hs.2.1.2 _ (root_in _)).1
      (hs.2.2 _ (root_in _)).1
    exact ⟨increase (r hf hl e) (by omega),
      ⟨fun _ hb => increase (u h cert hf hl hc.1 hs.2.1.1 _ hb) (by omega),
       fun _ hb => increase (v h cert hf hl hc.2.1 hs.2.1.2 _ hb) (by omega)⟩,
      fun _ hb => increase (w h cert hf hl hc.2.2 hs.2.2 _ hb) (by omega)⟩

end SIT.AxiomFrame.Term

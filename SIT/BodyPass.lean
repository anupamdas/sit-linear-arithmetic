import SIT.CreditTable
import SIT.NameDescriptions
import SIT.SchemaTyped

/-!
# One occurrence of each child in the description table

Each constructor has a fixed header. An argument has its own fixed
preamble (for instance the equality-mediated binder) followed by one
description. For a formula we take the description from an earlier
table row. For a unary name we use the binary name graph. There is
no recursive computation on a nonstandard formula outside the table.
-/
namespace SIT.BodyPass
open Semantics.RingOps Scan UniformB Words
open Scan.Grammar (Tallies slots formTags Args)
open Param (Model Ctx Fun WFun)

structure Layout where
  vars : List Nat
  fallback : Fm
  header : Tok → List Tok
  pre : Tok → Nat → List Tok
  live : ∀ (m : Model) d, m.R.word (header d) ≠ (m.R.stream m.ind).empty
  clean : ∀ (m : Model) d, (m.R.stream m.ind).clean (m.R.word (header d))
  preClean : ∀ (m : Model) d i, (m.R.stream m.ind).clean (m.R.word (pre d i))

namespace Layout
variable (L : Layout) (T : Tallies) (m : Model) (n : m.D) (r : m.R.Word)

def overhead (d : Tok) : List Bool → Nat
  | [] => 0
  | _ :: bs => (L.pre d bs.length).length + overhead d bs

def width (d : Tok) := (L.header d).length + L.overhead d (slots d)

noncomputable def cost := L.fallback.len + NameDescriptions.cost L.vars + (formTags.map L.width).sum

theorem width_le {d : Tok} (hd : d ∈ formTags) : L.width d ≤ L.cost := by
  have le : ∀ ds : List Tok, d ∈ ds → L.width d ≤ (ds.map L.width).sum := by
    intro ds
    induction ds with
    | nil => simp
    | cons a ds ih =>
      rw [List.map_cons,List.sum_cons]
      intro h
      rcases List.mem_cons.mp h with rfl|h
      · exact Nat.le_add_right _ _
      · exact Nat.le_trans (ih h) (Nat.le_add_left _ _)
  exact Nat.le_trans (le _ hd) (Nat.le_add_left _ _)

def input (b : Bool) (a z : m.R.Word) : Prop :=
  if b then T.markGrammar.form m n a ∧ (m.R.stream m.ind).lookup r a z
  else NameDescriptions.Describes L.vars n a z

def parts (d : Tok) : List Bool → m.R.Word → m.R.Word → Prop
  | [], x, y => x = (m.R.stream m.ind).empty ∧ y = (m.R.stream m.ind).empty
  | b :: bs, x, y =>
    ∃ a u, x = a ⋄ u ∧ ∃ z v, y = m.R.word (L.pre d bs.length) ⋄ z ⋄ v ∧
       L.input T m n r b a z ∧ parts d bs u v

def node (a b : m.R.Word) :=
  ∃ d ∈ formTags, ∃ x y, a = m.R.word [d] ⋄ x ∧ b = m.R.word (L.header d) ⋄ y ∧
    L.parts T m n r d (slots d) x y

def rule (depth : Nat) (p a b : m.R.Word) :=
  let M := T.markGrammar.tree.marked m n p depth a
  (M ∧ L.node T m n r a b) ∨ (¬ M ∧ b = m.R.word (Words.word L.fallback))

def row (depth : Nat) (p a b : m.R.Word) :=
  L.rule T m n r depth p a b ∧
  ∃ z, m.M.le z n ∧ power m a.scale L.cost = z ∧ m.M.le b.scale z

variable {Γ : Ctx} {bound : Fun Γ} {table x y p : WFun Γ}

theorem input_def (b : Bool) (k : Constants Γ) (hn : Num Γ bound) (hr : WNum Γ table)
    (hx : WNum Γ x) (hy : WNum Γ y) :
    Pred Γ (fun m i => L.input T m (bound m i) (table m i) b (x m i) (y m i)) := by
  cases b
  · exact NameDescriptions.describes_def _ k hn hx hy
  · exact (T.form_def k hn hx).and (hr.lookup hx hy k)

/-- Matching a fixed preamble only quantifies over the tested word. -/
theorem prefixed (ts : List Tok) (k : Constants Γ) (hx : WNum Γ x)
    {P : ∀ m, Γ.X m → m.R.Word → Prop}
    (h : ∀ {Δ : Ctx} {ρ : Param.Proj Δ Γ}, Param.Ext Δ Γ ρ → ∀ {a : WFun Δ}, WNum Δ a →
      Pred Δ (fun m i => P m (ρ m i) (a m i))) :
    Pred Γ (fun m i => ∃ a, x m i = m.R.word ts ⋄ a ∧ P m i a) := by
  refine (hx.cut k (P := fun m i u a => u = m.R.word ts ∧ P m i a) ?_).congr ?_
  · intro Δ ρ e u a hu ha
    exact (hu.literal (k.lift e) ts).and (h e ha)
  · intro m i
    exact ⟨fun ⟨_,a,he,rfl,ha⟩ => ⟨a,he,ha⟩,fun ⟨a,he,ha⟩ => ⟨_,a,he,rfl,ha⟩⟩

theorem parts_def (d : Tok) (bs : List Bool) (k : Constants Γ) (hn : Num Γ bound)
    (hr : WNum Γ table) (hx : WNum Γ x) (hy : WNum Γ y) :
    Pred Γ (fun m i => L.parts T m (bound m i) (table m i) d bs (x m i) (y m i)) := by
  induction bs generalizing Γ with
  | nil => exact (hx.eq k.empty).and (hy.eq k.empty)
  | cons b bs ih =>
    simp only [parts]
    apply hx.cut k
    intro Δ ρ f a u ha hu
    refine (prefixed (L.pre d bs.length) (k.lift f) (hy.lift f)
      (P := fun m i w => ∃ z v, w = z ⋄ v ∧
        L.input T m (bound m (ρ m i)) (table m (ρ m i)) b (a m i) z ∧
        L.parts T m (bound m (ρ m i)) (table m (ρ m i)) d bs (u m i) v) ?_).congr ?_
    · intro Θ τ g w hw
      apply hw.cut (k.lift (f.comp g))
      intro Ω σ j z v hz hv
      have e := (f.comp g).comp j
      exact (L.input_def T b (k.lift e) (hn.lift e) (hr.lift e)
        (ha.lift (g.comp j)) hz).and
        (ih (k.lift e) (hn.lift e) (hr.lift e) (hu.lift (g.comp j)) hv)
    · intro m i
      constructor
      · rintro ⟨w,h,z,v,rfl,h₁,h₂⟩
        exact ⟨z,v,h,h₁,h₂⟩
      · rintro ⟨z,v,h,h₁,h₂⟩
        exact ⟨z ⋄ v,h,z,v,rfl,h₁,h₂⟩

theorem node_def (k : Constants Γ) (hn : Num Γ bound) (hr : WNum Γ table)
    (hx : WNum Γ x) (hy : WNum Γ y) :
    Pred Γ (fun m i => L.node T m (bound m i) (table m i) (x m i) (y m i)) := by
  unfold node
  apply Pred.anyTag k
  intro d
  refine (prefixed [d] k hx (P := fun m i a => ∃ b, y m i = m.R.word (L.header d) ⋄ b ∧
    L.parts T m (bound m i) (table m i) d (slots d) a b) ?_).congr ?_
  · intro Δ ρ f a ha
    apply prefixed (L.header d) (k.lift f) (hy.lift f)
    intro Θ σ g b hb
    exact L.parts_def T d _ (k.lift (f.comp g)) (hn.lift (f.comp g))
      (hr.lift (f.comp g)) (ha.lift g) hb
  · intro m i
    exact ⟨fun ⟨a,h,b,g,u⟩ => ⟨a,b,h,g,u⟩,fun ⟨a,b,h,g,u⟩ => ⟨a,h,b,g,u⟩⟩

def spec (depth : Nat) : ModelTable.Spec where
  row m n p r := L.row T m n r depth p
  aux _ _ _ _ _ := True
  aux_def := by
    intro Γ n p t q k hn hp ht hq
    exact (hp.eq hp).congr (by simp)
  row_def := by
    intro Γ n p r a b k hn hp hr ha hb
    have hm := T.markGrammar.tree.marked_def depth k hn hp ha
    refine ((hm.and (L.node_def T k hn hr ha hb)).or (hm.neg.and
      (hb.literal k (Words.word L.fallback)))).and ?_
    apply Pred.bex hn
    intro Δ ρ f z hz
    exact (hz.scanPower (ha.lift f) (k.lift f) L.cost).and ((hb.scale.lift f).le hz)

end Layout
end SIT.BodyPass

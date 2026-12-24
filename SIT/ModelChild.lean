import SIT.ModelMark
import SIT.UniformPatterns
import SIT.UniformName
import SIT.ScanCuts

/-!
# Immediate formula children for the ordinary prefix grammar

The only input is a uniformly bounded, prefix-free formula test.
A unary constructor has just a left child. Names are skipped using the
exact unary name predicate, including both names of bounded quantification.
Atoms contribute no immediate formula children.
-/
namespace SIT.ModelMark
open Semantics RingOps Scan UniformB Words
open Param (Model Ctx WFun Fun)

/-- A formula test at a common certificate bound. -/
structure Grammar where
  form : ∀ m : Model, m.D → m.R.Word → Prop
  unambiguous : ∀ {m t a b u v}, form m t a → form m t b → a ⋄ u = b ⋄ v → a = b ∧ u = v
  defined : ∀ {Γ : Ctx} {n : Fun Γ} {x : WFun Γ}, Constants Γ → Num Γ n → WNum Γ x →
    Pred Γ (fun m e => form m (n m e) (x m e))

namespace Grammar
variable (F : Grammar) (m : Model) (t : m.D) (i : Bool)

def binary (u b : m.R.Word) : Prop :=
  ∃ l r, u = l ⋄ r ∧ F.form m t l ∧ F.form m t r ∧ b = (if i then r else l)

def skip (m : Model) : Nat → m.R.Word → m.R.Word → Prop
  | 0, u, b => u = b
  | n+1, u, b => ∃ x v, u = x ⋄ v ∧ x.isName ∧ skip m n v b

def unary (n : Nat) (u b : m.R.Word) : Prop :=
  i = false ∧ F.form m t b ∧ skip m n u b

def body (u b : m.R.Word) : Tok → Prop
  | .imp | .iff => F.binary m t i u b
  | .neg => F.unary m t i 0 u b
  | .all => F.unary m t i 1 u b
  | .bd => F.unary m t i 2 u b
  | _ => False

def tags : List Tok := [.imp,.iff,.neg,.all,.bd]

def child (a b : m.R.Word) : Prop :=
  ∃ x u, a = x ⋄ u ∧ ∃ d ∈ tags, m.R.word [d] = x ∧ F.body m t i u b d

variable {F m t i} {a b c u v : m.R.Word} {n : Nat} {d : Tok}

theorem skip_unique (h : skip m n u b) (g : skip m n u c) : b = c := by
  induction n generalizing u with
  | zero => exact Eq.trans (Eq.symm h) g
  | succ n ih =>
    obtain ⟨x,y,rfl,hx,hy⟩ := h
    obtain ⟨w,z,e,hw,hz⟩ := g
    obtain ⟨_,rfl⟩ := Word.name_prefix m.ind hx hw e
    exact ih hy hz

theorem skip_le (h : skip m n u b) : m.M.le b.scale u.scale := by
  induction n generalizing u with
  | zero =>
    cases (show u = b from h)
    exact m.R.refl _
  | succ n ih =>
    obtain ⟨x,y,rfl,_,hy⟩ := h
    exact m.R.trans (ih hy) (Word.right_le_cat_scale m.ind _ _)

theorem binary_unique (h : F.binary m t i u b) (g : F.binary m t i u c) : b = c := by
  obtain ⟨x,y,rfl,hx,_,rfl⟩ := h
  obtain ⟨w,z,e,hw,_,rfl⟩ := g
  obtain ⟨rfl,rfl⟩ := F.unambiguous hx hw e
  rfl

theorem binary_le (h : F.binary m t i u b) : m.M.le b.scale u.scale := by
  obtain ⟨x,y,rfl,_,_,rfl⟩ := h
  cases i
  · exact Word.left_le_cat_scale m.ind x y
  · exact Word.right_le_cat_scale m.ind x y

theorem body_unique (h : F.body m t i u b d) (g : F.body m t i u c d) : b = c := by
  cases d <;> simp only [body] at h g
  all_goals first | exact False.elim h | exact binary_unique h g | exact skip_unique h.2.2 g.2.2

theorem body_le (h : F.body m t i u b d) : m.M.le b.scale u.scale := by
  cases d <;> simp only [body] at h
  all_goals first | exact False.elim h | exact binary_le h | exact skip_le h.2.2

theorem child_unique (h : F.child m t i a b) (g : F.child m t i a c) : b = c := by
  obtain ⟨_,u,rfl,d,_,rfl,hb⟩ := h
  obtain ⟨_,v,e,f,_,rfl,hc⟩ := g
  obtain ⟨he,rfl⟩ := Word.same_cut m.ind e rfl
  cases List.cons.inj (m.R.word_inj he) |>.1
  exact body_unique hb hc

theorem child_shorter (h : F.child m t i a b) : m.R.LT b.scale a.scale := by
  obtain ⟨_,u,rfl,d,_,rfl,hb⟩ := h
  refine m.R.lt_of_le_of_lt (body_le hb) ?_
  have lt := (m.R.mul_lt _ _ _ u.scale_ne).mpr ((m.R.lt_emb 1 16).mpr (by decide))
  rw [m.R.one_mul] at lt
  exact lt

variable {Γ : Ctx} {z : Fun Γ} {x y w : WFun Γ}

theorem skip_def (n : Nat) (k : Constants Γ) (hx : WNum Γ x) (hy : WNum Γ y) :
    Pred Γ (fun m e => skip m n (x m e) (y m e)) := by
  induction n generalizing Γ with
  | zero => exact hx.eq hy
  | succ n ih =>
    simp only [skip]
    apply hx.cut k
    intro Δ ρ f u v hu hv
    exact (hu.isName (k.lift f)).and (ih (k.lift f) hv (hy.lift f))

theorem unary_def (F : Grammar) (i : Bool) (n : Nat) (k : Constants Γ)
    (hz : Num Γ z) (hx : WNum Γ x) (hy : WNum Γ y) :
    Pred Γ (fun m e => F.unary m (z m e) i n (x m e) (y m e)) := by
  have e : Pred Γ (fun _ _ => i = false) := by
    cases i
    · exact (hx.eq hx).congr (by simp)
    · exact (hx.eq hx).neg.congr (by simp)
  exact e.and ((F.defined k hz hy).and (skip_def n k hx hy))

theorem binary_def (F : Grammar) (i : Bool) (k : Constants Γ)
    (hz : Num Γ z) (hx : WNum Γ x) (hy : WNum Γ y) :
    Pred Γ (fun m e => F.binary m (z m e) i (x m e) (y m e)) := by
  unfold binary
  apply hx.cut k
  intro Δ ρ f u v hu hv
  refine (F.defined (k.lift f) (hz.lift f) hu).and ((F.defined (k.lift f) (hz.lift f) hv).and ?_)
  cases i
  · exact (hy.lift f).eq hu
  · exact (hy.lift f).eq hv

theorem body_def (F : Grammar) (i : Bool) (d : Tok) (k : Constants Γ)
    (hz : Num Γ z) (hx : WNum Γ x) (hy : WNum Γ y) :
    Pred Γ (fun m e => F.body m (z m e) i (x m e) (y m e) d) := by
  cases d <;> simp only [body]
  all_goals first | exact F.binary_def i k hz hx hy | exact F.unary_def i _ k hz hx hy | exact (hx.eq hx).neg.congr (by simp)

theorem payload_def (F : Grammar) (i : Bool) (ds : List Tok) (k : Constants Γ)
    (hz : Num Γ z) (hw : WNum Γ w) (hx : WNum Γ x) (hy : WNum Γ y) :
    Pred Γ (fun m e => ∃ d ∈ ds, m.R.word [d] = w m e ∧
      F.body m (z m e) i (x m e) (y m e) d) := by
  induction ds with
  | nil => exact (hx.eq hx).neg.congr (by simp)
  | cons d ds ih =>
    have h := (WordGraph.token k d).test
      (r := fun _ a => a) (Δ := Γ) ⟨fun _ g => g,fun g => g⟩ hw
    exact ((h.and (F.body_def i d k hz hx hy)).or ih).congr (by simp)

theorem child_def (F : Grammar) (i : Bool) (k : Constants Γ)
    (hz : Num Γ z) (hx : WNum Γ x) (hy : WNum Γ y) :
    Pred Γ (fun m e => F.child m (z m e) i (x m e) (y m e)) := by
  unfold child
  apply hx.cut k
  intro Δ ρ f u v hu hv
  exact F.payload_def i tags (k.lift f) (hz.lift f) hu hv (hy.lift f)

/-- The model marking construction now applies to this grammar. -/
def tree (F : Grammar) : Tree where
  child := F.child
  functional := child_unique
  shorter := child_shorter
  defined := F.child_def

theorem child_form (h : F.tree.child m t i a b) : F.form m t b := by
  obtain ⟨_,u,rfl,d,_,_,hb⟩ := h
  have bin : F.binary m t i u b → F.form m t b := by
    rintro ⟨x,y,_,hx,hy,rfl⟩
    cases i
    · exact hx
    · exact hy
  cases d <;> simp only [body] at hb
  all_goals first | exact False.elim hb | exact bin hb | exact hb.2.1

theorem imp_child (ha : F.form m t a) (hb : F.form m t b) (i : Bool) :
    F.tree.child m t i (m.R.word [.imp] ⋄ a ⋄ b) (if i then b else a) :=
  ⟨_,_,rfl,.imp,by decide,rfl,a,b,rfl,ha,hb,rfl⟩

theorem iff_child (ha : F.form m t a) (hb : F.form m t b) (i : Bool) :
    F.tree.child m t i (m.R.word [.iff] ⋄ a ⋄ b) (if i then b else a) :=
  ⟨_,_,rfl,.iff,by decide,rfl,a,b,rfl,ha,hb,rfl⟩

theorem neg_child (ha : F.form m t a) :
    F.tree.child m t false (m.R.word [.neg] ⋄ a) a :=
  ⟨_,_,rfl,.neg,by decide,rfl,rfl,ha,rfl⟩

theorem all_child (hu : u.isName) (ha : F.form m t a) :
    F.tree.child m t false (m.R.word [.all] ⋄ u ⋄ a) a :=
  ⟨_,_,rfl,.all,by decide,rfl,rfl,ha,u,a,rfl,hu,rfl⟩

theorem bd_child (hu : u.isName) (hv : v.isName) (ha : F.form m t a) :
    F.tree.child m t false (m.R.word [.bd] ⋄ u ⋄ v ⋄ a) a :=
  ⟨_,_,rfl,.bd,by decide,rfl,rfl,ha,u,_,rfl,hu,v,a,rfl,hv,rfl⟩

end Grammar
end SIT.ModelMark

import SIT.SharpCountedSyntax
import SIT.FragTableMark

/-! # Immediate formula children, with sharp access from a counted word -/
namespace SIT.Sharp.Mark
open FragDef Words Grammar FragCheck.Pattern
noncomputable section
variable {m : World} (i : Bool)

def binary (u b : m.R.Word) : Prop :=
  ∃ l r, u = l ⋄ r ∧ tallies.form m l ∧ tallies.form m r ∧ b = (if i then r else l)

def skip (m : World) : Nat → m.R.Word → m.R.Word → Prop
  | 0, u, b => u = b
  | n+1, u, b => ∃ x v, u = x ⋄ v ∧ x.isName ∧ skip m n v b

def unary (n : Nat) (u b : m.R.Word) : Prop :=
  i = false ∧ tallies.form m b ∧ skip m n u b

def body (u b : m.R.Word) : Tok → Prop
  | .imp | .iff => binary i u b
  | .neg => unary i 0 u b
  | .all => unary i 1 u b
  | .bd => unary i 2 u b
  | _ => False

def tags : List Tok := [.imp,.iff,.neg,.all,.bd]

def child (a b : m.R.Word) : Prop :=
  ∃ x u, a = x ⋄ u ∧ ∃ d ∈ tags, m.R.word [d] = x ∧ body i u b d

variable {i} {a b c u v : m.R.Word} {n : Nat} {d : Tok}

theorem skip_unique (h : skip m n u b) (g : skip m n u c) : b = c := by
  induction n generalizing u with
  | zero => exact Eq.trans (Eq.symm h) g
  | succ n ih =>
    obtain ⟨x,y,rfl,hx,hy⟩ := h
    obtain ⟨w,z,e,hw,hz⟩ := g
    obtain ⟨_,rfl⟩ := FragWord.Word.name_prefix m.ind hx hw e
    exact ih hy hz

theorem skip_le (h : skip m n u b) : m.M.le b.scale u.scale := by
  induction n generalizing u with
  | zero =>
    cases (show u = b from h)
    exact m.R.refl _
  | succ n ih =>
    obtain ⟨x,y,rfl,_,hy⟩ := h
    exact m.R.trans (ih hy) (FragWord.Word.right_le_cat_scale m.ind _ _)

theorem binary_unique (h : binary i u b) (g : binary i u c) : b = c := by
  obtain ⟨x,y,rfl,hx,_,rfl⟩ := h
  obtain ⟨w,z,e,hw,_,rfl⟩ := g
  obtain ⟨rfl,rfl⟩ := hx.prefix hw e
  rfl

theorem binary_le (h : binary i u b) : m.M.le b.scale u.scale := by
  obtain ⟨x,y,rfl,_,_,rfl⟩ := h
  cases i
  · exact FragWord.Word.left_le_cat_scale m.ind x y
  · exact FragWord.Word.right_le_cat_scale m.ind x y

theorem body_unique (h : body i u b d) (g : body i u c d) : b = c := by
  cases d <;> simp only [body] at h g
  all_goals first | exact False.elim h | exact binary_unique h g | exact skip_unique h.2.2 g.2.2

theorem body_le (h : body i u b d) : m.M.le b.scale u.scale := by
  cases d <;> simp only [body] at h
  all_goals first | exact False.elim h | exact binary_le h | exact skip_le h.2.2

theorem child_unique (h : child i a b) (g : child i a c) : b = c := by
  obtain ⟨_,u,rfl,d,_,rfl,hb⟩ := h
  obtain ⟨_,v,e,f,_,rfl,hc⟩ := g
  obtain ⟨he,rfl⟩ := FragWord.Word.same_cut m.ind e rfl
  cases List.cons.inj (m.R.word_inj he) |>.1
  exact body_unique hb hc

theorem child_shorter (h : child i a b) : m.R.LT b.scale a.scale := by
  obtain ⟨_,u,rfl,d,_,rfl,hb⟩ := h
  refine m.R.lt_of_le_of_lt (body_le hb) ?_
  have lt := (m.R.mul_lt _ _ _ u.scale_ne).mpr ((m.R.lt_emb 1 16).mpr (by decide))
  rw [m.R.one_mul] at lt
  exact lt

theorem child_form (h : child i a b) : tallies.form m b := by
  obtain ⟨_,u,rfl,d,_,_,hb⟩ := h
  have bin : binary i u b → tallies.form m b := by
    rintro ⟨x,y,_,hx,hy,rfl⟩
    cases i
    · exact hx
    · exact hy
  cases d <;> simp only [body] at hb
  all_goals first | exact False.elim hb | exact bin hb | exact hb.2.1

theorem imp_child (ha : tallies.form m a) (hb : tallies.form m b) (i : Bool) :
    child i (m.R.word [.imp] ⋄ a ⋄ b) (if i then b else a) :=
  ⟨_,_,rfl,.imp,by decide,rfl,a,b,rfl,ha,hb,rfl⟩

theorem iff_child (ha : tallies.form m a) (hb : tallies.form m b) (i : Bool) :
    child i (m.R.word [.iff] ⋄ a ⋄ b) (if i then b else a) :=
  ⟨_,_,rfl,.iff,by decide,rfl,a,b,rfl,ha,hb,rfl⟩

theorem neg_child (ha : tallies.form m a) :
    child false (m.R.word [.neg] ⋄ a) a :=
  ⟨_,_,rfl,.neg,by decide,rfl,rfl,ha,rfl⟩

theorem all_child (hu : u.isName) (ha : tallies.form m a) :
    child false (m.R.word [.all] ⋄ u ⋄ a) a :=
  ⟨_,_,rfl,.all,by decide,rfl,rfl,ha,u,a,rfl,hu,rfl⟩

theorem bd_child (hu : u.isName) (hv : v.isName) (ha : tallies.form m a) :
    child false (m.R.word [.bd] ⋄ u ⋄ v ⋄ a) a :=
  ⟨_,_,rfl,.bd,by decide,rfl,rfl,ha,u,_,rfl,hu,v,a,rfl,hv,rfl⟩


theorem skip_inside (h : skip m n u b) : Occurs m.stream b u := by
  induction n generalizing u with
  | zero =>
    cases (show u = b from h)
    exact .self _ _
  | succ n ih =>
    obtain ⟨x,y,rfl,_,hy⟩ := h
    exact (ih hy).right x

theorem binary_inside (h : binary i u b) : Occurs m.stream b u := by
  obtain ⟨x,y,rfl,_,_,rfl⟩ := h
  cases i
  · exact (Occurs.self _ _).left _
  · exact (Occurs.self _ _).right _

theorem body_inside (h : body i u b d) : Occurs m.stream b u := by
  cases d <;> simp only [body] at h
  all_goals first | exact False.elim h | exact binary_inside h | exact skip_inside h.2.2

theorem child_inside (h : child i a b) : Occurs m.stream b a := by
  obtain ⟨x,u,rfl,d,_,_,hb⟩ := h
  exact (body_inside hb).right _

variable {Γ : Ctx m.D} {x y w : WFn m.h Γ}

theorem skip_def (n : Nat) (hx : Counted m Γ x) (hy : Counted m Γ y) :
    Pred m.O Γ (fun e => skip m n (x e) (y e)) := by
  induction n generalizing Γ with
  | zero => exact hx.toWordDef.eq hy.toWordDef
  | succ n ih =>
    simp only [skip]
    apply hx.cut
    intro Δ ρ f u v hu hv
    exact hu.toWordDef.isName.and (ih hv (hy.lift f))

theorem unary_def (i : Bool) (n : Nat) (hx : Counted m Γ x) (hy : Counted m Γ y) :
    Pred m.O Γ (fun e => unary i n (x e) (y e)) := by
  have e : Pred m.O Γ (fun _ => i = false) := by
    cases i
    · exact (hx.toWordDef.eq hx.toWordDef).congr (by simp)
    · exact (hx.toWordDef.eq hx.toWordDef).neg.congr (by simp)
  exact e.and (hy.form.and (skip_def n hx hy))

theorem binary_def (i : Bool) (hx : Counted m Γ x) (hy : Counted m Γ y) :
    Pred m.O Γ (fun e => binary i (x e) (y e)) := by
  unfold binary
  apply hx.cut
  intro Δ ρ f u v hu hv
  refine hu.form.and (hv.form.and ?_)
  cases i
  · exact (hy.toWordDef.lift f).eq hu.toWordDef
  · exact (hy.toWordDef.lift f).eq hv.toWordDef

theorem body_def (i : Bool) (d : Tok) (hx : Counted m Γ x) (hy : Counted m Γ y) :
    Pred m.O Γ (fun e => body i (x e) (y e) d) := by
  cases d <;> simp only [body]
  all_goals first | exact binary_def i hx hy | exact unary_def i _ hx hy
                  | exact (hx.toWordDef.eq hx.toWordDef).neg.congr (by simp)

theorem child_def (i : Bool) (hx : Counted m Γ x) (hy : Counted m Γ y) :
    Pred m.O Γ (fun e => child i (x e) (y e)) := by
  unfold child
  apply hx.cut
  intro Δ ρ f u v hu hv
  apply Counted.anyTag (m := m)
  intro t
  exact ((WordDef.word m Δ [t]).eq hu.toWordDef).and (body_def i t hv (hy.lift f))

end
end SIT.Sharp.Mark

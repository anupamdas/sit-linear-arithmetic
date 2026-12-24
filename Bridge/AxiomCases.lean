import Bridge.Branches

/-!
# Finite diagrams of the schematic polynomial-induction axioms

The same list covers every input, including nonstandard names and
induction matrices. The diagrams carry repeated term identifiers and
the exact name inequalities needed for reassembly.
-/
namespace SIT.Sharp.Recast.Axiom
open FragCheck.Pattern Words
noncomputable section

abbrev tests (m : World) := SIT.Sharp.Syntax.exam m

inductive Term where
  | name (i : Nat)
  | arg (i : Nat)
  | matrix
  | lit (i : Nat)
  | one (d : Tok) (a : Term)
  | two (d : Tok) (a b : Term)
  | three (d : Tok) (a b c : Term)
  deriving DecidableEq

abbrev F := Form Term
abbrev Env (m : World) := Term → m.R.Word

namespace Term
variable {m : World}


def eval (ρ : Env m) : Term → m.R.Word
  | lit i => m.R.word (varWord i)
  | one d a => m.R.word [d] ⋄ eval ρ a
  | two d a b => m.R.word [d] ⋄ eval ρ a ⋄ eval ρ b
  | three d a b c => m.R.word [d] ⋄ (eval ρ a ⋄ eval ρ b) ⋄ eval ρ c
  | t => ρ t

def checks (ρ : Env m) : Term → Prop
  | name i => (tests m).name (ρ (.name i))
  | arg i => (tests m).form (ρ (.arg i))
  | matrix => (tests m).matrix (ρ .matrix)
  | lit _ => True
  | one _ a => checks ρ a
  | two _ a b => checks ρ a ∧ checks ρ b
  | three _ a b c => checks ρ a ∧ checks ρ b ∧ checks ρ c

open Grammar (slots formTags)
def flag : Term → Bool
  | name _ | lit _ => false
  | _ => true

def level : Term → Nat
  | one _ a => a.level + 1
  | two _ a b => max a.level b.level + 1
  | three _ a b c => max a.level (max b.level c.level) + 1
  | _ => 0

def subs : Term → List Term
  | one d a => one d a :: a.subs
  | two d a b => two d a b :: (a.subs ++ b.subs)
  | three d a b c => three d a b c :: (a.subs ++ b.subs ++ c.subs)
  | t => [t]

def valid : Term → Bool
  | lit i => decide (i ≤ 4)
  | one d a => decide (d ∈ formTags ∧ slots d = [a.flag]) && a.valid
  | two d a b => decide (d ∈ formTags ∧ slots d = [a.flag,b.flag]) && a.valid && b.valid
  | three d a b c =>
    decide (d ∈ formTags ∧ slots d = [a.flag,b.flag,c.flag]) && a.valid && b.valid && c.valid
  | _ => true

/-- In the literal schemata a bounded binder has a single opaque formula
argument. This is checked on the actual list of patterns. -/
def opaqueBody : Term → Bool
  | .one _ a => opaqueBody a
  | .two _ a b => opaqueBody a && opaqueBody b
  | .three d a b c =>
    opaqueBody a && opaqueBody b && opaqueBody c && decide (d ≠ .bd ∨ c = .arg 0)
  | _ => true

end Term

structure Scheme where
  root : Term
  ne : List (Nat × Nat)

def Scheme.sep {m : World} (s : Scheme) (ρ : Env m) :=
  ∀ p ∈ s.ne, ρ (.name p.1) ≠ ρ (.name p.2)

def Scheme.good (s : Scheme) :=
  s.root.valid ∧ s.root.flag ∧ s.root.level ≤ 15 ∧
    (∀ p ∈ s.ne, Term.name p.1 ∈ s.root.subs ∧ Term.name p.2 ∈ s.root.subs) ∧
    ∀ {m : World} (ρ : Env m), s.root.checks ρ → s.sep ρ → (labels m).ax (s.root.eval ρ)


open ModelSchema
private def coversQuery (q : Query) :=
  ∃ schemes : List Scheme, (∀ s ∈ schemes, s.good ∧ s.root.opaqueBody) ∧
    ∀ {m : World} {a : m.R.Word}, FragCheck.Pattern.run hasWords (tests m) a (fun _ => m.R.word []) q →
      (∃ B ∈ T0.axioms, a = m.R.word (word B)) ∨
      ∃ s ∈ schemes, ∃ ρ : Env m, s.root.checks ρ ∧ s.sep ρ ∧ s.root.eval ρ = a

private theorem combine {q r : Query} (h : coversQuery q) (g : coversQuery r) :
    coversQuery (.either q r) := by
  obtain ⟨xs,goodX,coverX⟩ := h
  obtain ⟨ys,goodY,coverY⟩ := g
  refine ⟨xs ++ ys,?_,?_⟩
  · intro s hs
    rcases List.mem_append.mp hs with h|h
    · exact goodX s h
    · exact goodY s h
  intro m a ha
  rcases ha with h|h
  · rcases coverX h with h|⟨s,hs,hs'⟩
    · exact .inl h
    exact .inr ⟨s,List.mem_append_left _ hs,hs'⟩
  · rcases coverY h with h|⟨s,hs,hs'⟩
    · exact .inl h
    exact .inr ⟨s,List.mem_append_right _ hs,hs'⟩

private theorem single {q : Query} (s : Scheme) (side : s.root.opaqueBody) (good : s.good)
    (cover : ∀ {m : World} {a : m.R.Word}, FragCheck.Pattern.run hasWords (tests m) a (fun _ => m.R.word []) q →
      ∃ ρ : Env m, s.root.checks ρ ∧ s.sep ρ ∧ s.root.eval ρ = a) :
    coversQuery q := by
  refine ⟨[s],by simp [good,side],?_⟩
  intro m a h
  exact .inr ⟨s,by simp,cover h⟩

private theorem basic : coversQuery .basic := by
  refine ⟨[],by simp,?_⟩
  rintro m a ⟨B,hB,h⟩
  exact .inl ⟨B,hB,h.symm⟩

private def env {m : World} (ρ : Nat → m.R.Word) : Env m
  | .name i | .arg i => ρ i
  | _ => ρ 0

private def frame_k : Scheme :=
  ⟨(.two .imp (.arg 1) (.two .imp (.arg 0) (.arg 1))),[]⟩

private theorem case_k : coversQuery kCase := by
  refine single frame_k (by decide) ⟨by decide,rfl,by decide,?_,?_⟩ ?_
  · simp only [frame_k,List.forall_mem_cons,List.forall_mem_nil]
    decide
  · intro m ρ h _
    apply logical
    exact (logic m).ax_k hasWords h.1 h.2.1
  · rintro m a ⟨A,_,hA,B,_,hB,he⟩
    refine ⟨env (extend (extend (fun _ => m.R.word []) A) B),
      ⟨hA,⟨hB,hA⟩⟩,?_,he⟩
    simp only [Scheme.sep,frame_k,List.forall_mem_cons,List.forall_mem_nil]
    exact by simp

private def frame_s : Scheme :=
  ⟨(.two .imp (.two .imp (.arg 2) (.two .imp (.arg 1) (.arg 0))) (.two .imp (.two .imp (.arg 2) (.arg 1)) (.two .imp (.arg 2) (.arg 0)))),[]⟩

private theorem case_s : coversQuery sCase := by
  refine single frame_s (by decide) ⟨by decide,rfl,by decide,?_,?_⟩ ?_
  · simp only [frame_s,List.forall_mem_cons,List.forall_mem_nil]
    decide
  · intro m ρ h _
    apply logical
    exact (logic m).ax_s hasWords h.1.1 h.1.2.1 h.1.2.2
  · rintro m a ⟨A,_,hA,B,_,hB,C,_,hC,he⟩
    refine ⟨env (extend (extend (extend (fun _ => m.R.word []) A) B) C),
      ⟨⟨hA,⟨hB,hC⟩⟩,⟨⟨hA,hB⟩,⟨hA,hC⟩⟩⟩,?_,he⟩
    simp only [Scheme.sep,frame_s,List.forall_mem_cons,List.forall_mem_nil]
    exact by simp

private def frame_cl : Scheme :=
  ⟨(.two .imp (.two .imp (.one .neg (.arg 1)) (.one .neg (.arg 0))) (.two .imp (.arg 0) (.arg 1))),[]⟩

private theorem case_cl : coversQuery clCase := by
  refine single frame_cl (by decide) ⟨by decide,rfl,by decide,?_,?_⟩ ?_
  · simp only [frame_cl,List.forall_mem_cons,List.forall_mem_nil]
    decide
  · intro m ρ h _
    apply logical
    exact (logic m).ax_cl hasWords h.1.1 h.1.2
  · rintro m a ⟨A,_,hA,B,_,hB,he⟩
    refine ⟨env (extend (extend (fun _ => m.R.word []) A) B),
      ⟨⟨hA,hB⟩,⟨hB,hA⟩⟩,?_,he⟩
    simp only [Scheme.sep,frame_cl,List.forall_mem_cons,List.forall_mem_nil]
    exact by simp

private def frame_iL : Scheme :=
  ⟨(.two .imp (.two .iff (.arg 1) (.arg 0)) (.two .imp (.arg 1) (.arg 0))),[]⟩

private theorem case_iL : coversQuery iLCase := by
  refine single frame_iL (by decide) ⟨by decide,rfl,by decide,?_,?_⟩ ?_
  · simp only [frame_iL,List.forall_mem_cons,List.forall_mem_nil]
    decide
  · intro m ρ h _
    apply logical
    exact (logic m).ax_iL hasWords h.1.1 h.1.2
  · rintro m a ⟨A,_,hA,B,_,hB,he⟩
    refine ⟨env (extend (extend (fun _ => m.R.word []) A) B),
      ⟨⟨hA,hB⟩,⟨hA,hB⟩⟩,?_,he⟩
    simp only [Scheme.sep,frame_iL,List.forall_mem_cons,List.forall_mem_nil]
    exact by simp

private def frame_iR : Scheme :=
  ⟨(.two .imp (.two .iff (.arg 1) (.arg 0)) (.two .imp (.arg 0) (.arg 1))),[]⟩

private theorem case_iR : coversQuery iRCase := by
  refine single frame_iR (by decide) ⟨by decide,rfl,by decide,?_,?_⟩ ?_
  · simp only [frame_iR,List.forall_mem_cons,List.forall_mem_nil]
    decide
  · intro m ρ h _
    apply logical
    exact (logic m).ax_iR hasWords h.1.1 h.1.2
  · rintro m a ⟨A,_,hA,B,_,hB,he⟩
    refine ⟨env (extend (extend (fun _ => m.R.word []) A) B),
      ⟨⟨hA,hB⟩,⟨hB,hA⟩⟩,?_,he⟩
    simp only [Scheme.sep,frame_iR,List.forall_mem_cons,List.forall_mem_nil]
    exact by simp

private def frame_iI : Scheme :=
  ⟨(.two .imp (.two .imp (.arg 1) (.arg 0)) (.two .imp (.two .imp (.arg 0) (.arg 1)) (.two .iff (.arg 1) (.arg 0)))),[]⟩

private theorem case_iI : coversQuery iICase := by
  refine single frame_iI (by decide) ⟨by decide,rfl,by decide,?_,?_⟩ ?_
  · simp only [frame_iI,List.forall_mem_cons,List.forall_mem_nil]
    decide
  · intro m ρ h _
    apply logical
    exact (logic m).ax_iI hasWords h.1.1 h.1.2
  · rintro m a ⟨A,_,hA,B,_,hB,he⟩
    refine ⟨env (extend (extend (fun _ => m.R.word []) A) B),
      ⟨⟨hA,hB⟩,⟨⟨hB,hA⟩,⟨hA,hB⟩⟩⟩,?_,he⟩
    simp only [Scheme.sep,frame_iI,List.forall_mem_cons,List.forall_mem_nil]
    exact by simp

private theorem group_propositional : coversQuery propositional :=
  (combine case_k (combine case_s (combine case_cl (combine case_iL (combine case_iR case_iI)))))

private def frame_dist : Scheme :=
  ⟨(.two .imp (.two .all (.name 2) (.two .imp (.arg 1) (.arg 0))) (.two .imp (.two .all (.name 2) (.arg 1)) (.two .all (.name 2) (.arg 0)))),[]⟩

private theorem case_dist : coversQuery distCase := by
  refine single frame_dist (by decide) ⟨by decide,rfl,by decide,?_,?_⟩ ?_
  · simp only [frame_dist,List.forall_mem_cons,List.forall_mem_nil]
    decide
  · intro m ρ h _
    apply logical
    exact (logic m).ax_dist hasWords h.1.1 h.1.2.1 h.1.2.2
  · rintro m a ⟨x,_,hx,A,_,hA,B,_,hB,he⟩
    refine ⟨env (extend (extend (extend (fun _ => m.R.word []) x) A) B),
      ⟨⟨hx,⟨hA,hB⟩⟩,⟨⟨hx,hA⟩,⟨hx,hB⟩⟩⟩,?_,he⟩
    simp only [Scheme.sep,frame_dist,List.forall_mem_cons,List.forall_mem_nil]
    exact by simp

private def frame_t : Scheme :=
  ⟨(.two .imp (.two .all (.name 1) (.arg 0)) (.arg 0)),[]⟩

private theorem case_t : coversQuery tCase := by
  refine single frame_t (by decide) ⟨by decide,rfl,by decide,?_,?_⟩ ?_
  · simp only [frame_t,List.forall_mem_cons,List.forall_mem_nil]
    decide
  · intro m ρ h _
    apply logical
    exact (logic m).ax_t hasWords h.1.1 h.1.2
  · rintro m a ⟨x,_,hx,A,_,hA,he⟩
    refine ⟨env (extend (extend (fun _ => m.R.word []) x) A),
      ⟨⟨hx,hA⟩,hA⟩,?_,he⟩
    simp only [Scheme.sep,frame_t,List.forall_mem_cons,List.forall_mem_nil]
    exact by simp

private def frame_four : Scheme :=
  ⟨(.two .imp (.two .all (.name 1) (.arg 0)) (.two .all (.name 1) (.two .all (.name 1) (.arg 0)))),[]⟩

private theorem case_four : coversQuery fourCase := by
  refine single frame_four (by decide) ⟨by decide,rfl,by decide,?_,?_⟩ ?_
  · simp only [frame_four,List.forall_mem_cons,List.forall_mem_nil]
    decide
  · intro m ρ h _
    apply logical
    exact (logic m).ax_four hasWords h.1.1 h.1.2
  · rintro m a ⟨x,_,hx,A,_,hA,he⟩
    refine ⟨env (extend (extend (fun _ => m.R.word []) x) A),
      ⟨⟨hx,hA⟩,⟨hx,⟨hx,hA⟩⟩⟩,?_,he⟩
    simp only [Scheme.sep,frame_four,List.forall_mem_cons,List.forall_mem_nil]
    exact by simp

private def frame_comm : Scheme :=
  ⟨(.two .imp (.two .all (.name 2) (.two .all (.name 1) (.arg 0))) (.two .all (.name 1) (.two .all (.name 2) (.arg 0)))),[]⟩

private theorem case_comm : coversQuery commCase := by
  refine single frame_comm (by decide) ⟨by decide,rfl,by decide,?_,?_⟩ ?_
  · simp only [frame_comm,List.forall_mem_cons,List.forall_mem_nil]
    decide
  · intro m ρ h _
    apply logical
    exact (logic m).ax_comm hasWords h.1.1 h.1.2.1 h.1.2.2
  · rintro m a ⟨x,_,hx,y,_,hy,A,_,hA,he⟩
    refine ⟨env (extend (extend (extend (fun _ => m.R.word []) x) y) A),
      ⟨⟨hx,⟨hy,hA⟩⟩,⟨hy,⟨hx,hA⟩⟩⟩,?_,he⟩
    simp only [Scheme.sep,frame_comm,List.forall_mem_cons,List.forall_mem_nil]
    exact by simp

private def frame_five : Scheme :=
  ⟨(.two .imp (.one .neg (.two .all (.name 1) (.arg 0))) (.two .all (.name 1) (.one .neg (.two .all (.name 1) (.arg 0))))),[]⟩

private theorem case_five : coversQuery fiveCase := by
  refine single frame_five (by decide) ⟨by decide,rfl,by decide,?_,?_⟩ ?_
  · simp only [frame_five,List.forall_mem_cons,List.forall_mem_nil]
    decide
  · intro m ρ h _
    apply logical
    exact (logic m).ax_five hasWords h.1.1 h.1.2
  · rintro m a ⟨x,_,hx,A,_,hA,he⟩
    refine ⟨env (extend (extend (fun _ => m.R.word []) x) A),
      ⟨⟨hx,hA⟩,⟨hx,⟨hx,hA⟩⟩⟩,?_,he⟩
    simp only [Scheme.sep,frame_five,List.forall_mem_cons,List.forall_mem_nil]
    exact by simp

private theorem group_quantifier : coversQuery quantifier :=
  (combine case_dist (combine case_t (combine case_four (combine case_comm case_five))))

private def frame_eqRefl : Scheme :=
  ⟨(.two .eq (.name 0) (.name 0)),[]⟩

private theorem case_eqRefl : coversQuery eqReflCase := by
  refine single frame_eqRefl (by decide) ⟨by decide,rfl,by decide,?_,?_⟩ ?_
  · simp only [frame_eqRefl,List.forall_mem_cons,List.forall_mem_nil]
    decide
  · intro m ρ h _
    apply logical
    exact (logic m).ax_eqRefl hasWords h.1
  · rintro m a ⟨x,_,hx,he⟩
    refine ⟨env (extend (fun _ => m.R.word []) x),
      ⟨hx,hx⟩,?_,he⟩
    simp only [Scheme.sep,frame_eqRefl,List.forall_mem_cons,List.forall_mem_nil]
    exact by simp

private def frame_eqSymm : Scheme :=
  ⟨(.two .imp (.two .eq (.name 1) (.name 0)) (.two .eq (.name 0) (.name 1))),[]⟩

private theorem case_eqSymm : coversQuery eqSymmCase := by
  refine single frame_eqSymm (by decide) ⟨by decide,rfl,by decide,?_,?_⟩ ?_
  · simp only [frame_eqSymm,List.forall_mem_cons,List.forall_mem_nil]
    decide
  · intro m ρ h _
    apply logical
    exact (logic m).ax_eqSymm hasWords h.1.1 h.1.2
  · rintro m a ⟨x,_,hx,y,_,hy,he⟩
    refine ⟨env (extend (extend (fun _ => m.R.word []) x) y),
      ⟨⟨hx,hy⟩,⟨hy,hx⟩⟩,?_,he⟩
    simp only [Scheme.sep,frame_eqSymm,List.forall_mem_cons,List.forall_mem_nil]
    exact by simp

private def frame_eqTrans : Scheme :=
  ⟨(.two .imp (.two .eq (.name 2) (.name 1)) (.two .imp (.two .eq (.name 1) (.name 0)) (.two .eq (.name 2) (.name 0)))),[]⟩

private theorem case_eqTrans : coversQuery eqTransCase := by
  refine single frame_eqTrans (by decide) ⟨by decide,rfl,by decide,?_,?_⟩ ?_
  · simp only [frame_eqTrans,List.forall_mem_cons,List.forall_mem_nil]
    decide
  · intro m ρ h _
    apply logical
    exact (logic m).ax_eqTrans hasWords h.1.1 h.1.2 h.2.1.2
  · rintro m a ⟨x,_,hx,y,_,hy,z,_,hz,he⟩
    refine ⟨env (extend (extend (extend (fun _ => m.R.word []) x) y) z),
      ⟨⟨hx,hy⟩,⟨⟨hy,hz⟩,⟨hx,hz⟩⟩⟩,?_,he⟩
    simp only [Scheme.sep,frame_eqTrans,List.forall_mem_cons,List.forall_mem_nil]
    exact by simp

private def frame_den : Scheme :=
  ⟨(.one .neg (.two .all (.name 1) (.one .neg (.two .eq (.name 1) (.name 0))))),[(1,0)]⟩

private theorem case_den : coversQuery denCase := by
  refine single frame_den (by decide) ⟨by decide,rfl,by decide,?_,?_⟩ ?_
  · simp only [frame_den,List.forall_mem_cons,List.forall_mem_nil]
    decide
  · intro m ρ h sep
    apply logical
    exact (logic m).ax_den hasWords h.1 h.2.2
      (sep (1,0) (by simp [frame_den]))
  · rintro m a ⟨x,_,hx,y,_,hy,hxy,he⟩
    refine ⟨env (extend (extend (fun _ => m.R.word []) x) y),
      ⟨hx,⟨hx,hy⟩⟩,?_,he⟩
    simp only [Scheme.sep,frame_den,List.forall_mem_cons,List.forall_mem_nil]
    exact ⟨hxy,by simp⟩

private def frame_ax12 : Scheme :=
  ⟨(.two .imp (.two .eq (.name 2) (.name 1)) (.two .imp (.two .all (.name 1) (.arg 0)) (.two .all (.name 2) (.two .imp (.two .eq (.name 2) (.name 1)) (.arg 0))))),[]⟩

private theorem case_ax12 : coversQuery ax12Case := by
  refine single frame_ax12 (by decide) ⟨by decide,rfl,by decide,?_,?_⟩ ?_
  · simp only [frame_ax12,List.forall_mem_cons,List.forall_mem_nil]
    decide
  · intro m ρ h _
    apply logical
    exact (logic m).ax_ax12 hasWords h.1.1 h.1.2 h.2.1.2
  · rintro m a ⟨x,_,hx,y,_,hy,A,_,hA,he⟩
    refine ⟨env (extend (extend (extend (fun _ => m.R.word []) x) y) A),
      ⟨⟨hx,hy⟩,⟨⟨hy,hA⟩,⟨hx,⟨⟨hx,hy⟩,hA⟩⟩⟩⟩,?_,he⟩
    simp only [Scheme.sep,frame_ax12,List.forall_mem_cons,List.forall_mem_nil]
    exact by simp

private def frame_bd : Scheme :=
  ⟨(.two .iff (.three .bd (.name 2) (.name 1) (.arg 0)) (.two .all (.name 2) (.two .imp (.two .le (.name 2) (.name 1)) (.arg 0)))),[(2,1)]⟩

private theorem case_bd : coversQuery bdCase := by
  refine single frame_bd (by decide) ⟨by decide,rfl,by decide,?_,?_⟩ ?_
  · simp only [frame_bd,List.forall_mem_cons,List.forall_mem_nil]
    decide
  · intro m ρ h sep
    apply logical
    exact (logic m).ax_bd hasWords h.1.1 h.1.2.1 h.1.2.2
      (sep (2,1) (by simp [frame_bd]))
  · rintro m a ⟨x,_,hx,y,_,hy,A,_,hA,hxy,he⟩
    refine ⟨env (extend (extend (extend (fun _ => m.R.word []) x) y) A),
      ⟨⟨hx,hy,hA⟩,⟨hx,⟨⟨hx,hy⟩,hA⟩⟩⟩,?_,he⟩
    simp only [Scheme.sep,frame_bd,List.forall_mem_cons,List.forall_mem_nil]
    exact ⟨hxy,by simp⟩

def half : Term :=
  .two .all (.lit 4)
    (.two .imp (.three .add (.lit 0) (.lit 0) (.lit 4))
      (.two .imp (.one .neg (.two .eq (.lit 4) (.lit 1))) (.two .succ (.lit 4) (.lit 1))))

theorem half_spelling {m : World} (ρ : Env m) :
    half.eval ρ = m.R.word (word Blocks.halfTest) := by
  have cat (d : Tok) (x y : List Tok) := MatrixScan.cons_eq m d (x++y)
  have pair (d e : Tok) (x : List Tok) := MatrixScan.cons_eq m d (e::x)
  simp only [half,Term.eval,Blocks.halfTest,FragPresentation.Instr.guard,Form.eq,
    word,atomWord,cat,pair,MatrixScan.append_eq,assoc]

private def frame_ind : Scheme :=
  ⟨(.two .imp (.one .neg (.two .imp
    (.two .all (.lit 0) (.two .imp (.one .zero (.lit 0)) .matrix))
    (.one .neg (.two .all (.lit 1) (.two .imp
      (.two .all (.lit 0) (.two .imp half .matrix))
      (.two .all (.lit 0) (.two .imp (.two .eq (.lit 0) (.lit 1)) .matrix)))))))
    (.two .all (.lit 0) .matrix)),[]⟩

private theorem frame_spelling {m : World} (ρ : Env m) :
    frame_ind.root.eval ρ = scheme (ρ .matrix) := by
  simp only [frame_ind,Term.eval,half_spelling]
  rfl

private theorem case_ind : coversQuery (Blocks.Parser.inductionCase .pind) := by
  refine single frame_ind (by decide) ⟨by decide,rfl,by decide,?_,?_⟩ ?_
  · simp only [frame_ind,List.forall_mem_cons,List.forall_mem_nil]
    decide
  · intro m ρ h _
    rw [frame_spelling]
    exact polynomial_intro h.1.1.2.2
  · rintro m a ⟨A,_,hA,he⟩
    refine ⟨env (extend (fun _ => m.R.word []) A),?_,?_,?_⟩
    · simp only [frame_ind,half,Term.checks,true_and,and_true,and_self]
      exact hA
    · simp [Scheme.sep,frame_ind]
    · rw [frame_spelling]
      exact (Matcher.expr_eq m (extend (fun _ => m.R.word []) A)
        (Blocks.Parser.polynomial (.arg 0))).trans he

private theorem group_other : coversQuery Recast.other :=
  (combine case_eqRefl (combine case_eqSymm (combine case_eqTrans (combine case_den (combine case_ax12 (combine case_bd case_ind))))))

private def frame_congr_zero : Scheme :=
  ⟨(.two .imp (.two .eq (.name 1) (.name 0)) (.two .imp (.one .zero (.name 1)) (.one .zero (.name 0)))),[]⟩

private theorem case_congr_zero : coversQuery congr_zeroCase := by
  refine single frame_congr_zero (by decide) ⟨by decide,rfl,by decide,?_,?_⟩ ?_
  · simp only [frame_congr_zero,List.forall_mem_cons,List.forall_mem_nil]
    decide
  · intro m ρ h _
    apply logical
    exact (logic m).ax_congr_zero hasWords h.1.1 h.1.2
  · rintro m a ⟨x,_,hx,y,_,hy,he⟩
    refine ⟨env (extend (extend (fun _ => m.R.word []) x) y),
      ⟨⟨hx,hy⟩,⟨hx,hy⟩⟩,?_,he⟩
    simp only [Scheme.sep,frame_congr_zero,List.forall_mem_cons,List.forall_mem_nil]
    exact by simp

private def frame_congr_succL : Scheme :=
  ⟨(.two .imp (.two .eq (.name 1) (.name 0)) (.two .imp (.two .succ (.name 1) (.name 2)) (.two .succ (.name 0) (.name 2)))),[]⟩

private theorem case_congr_succL : coversQuery congr_succLCase := by
  refine single frame_congr_succL (by decide) ⟨by decide,rfl,by decide,?_,?_⟩ ?_
  · simp only [frame_congr_succL,List.forall_mem_cons,List.forall_mem_nil]
    decide
  · intro m ρ h _
    apply logical
    exact (logic m).ax_congr_succL hasWords h.2.1.2 h.1.1 h.1.2
  · rintro m a ⟨z,_,hz,x,_,hx,y,_,hy,he⟩
    refine ⟨env (extend (extend (extend (fun _ => m.R.word []) z) x) y),
      ⟨⟨hx,hy⟩,⟨⟨hx,hz⟩,⟨hy,hz⟩⟩⟩,?_,he⟩
    simp only [Scheme.sep,frame_congr_succL,List.forall_mem_cons,List.forall_mem_nil]
    exact by simp

private def frame_congr_succR : Scheme :=
  ⟨(.two .imp (.two .eq (.name 1) (.name 0)) (.two .imp (.two .succ (.name 2) (.name 1)) (.two .succ (.name 2) (.name 0)))),[]⟩

private theorem case_congr_succR : coversQuery congr_succRCase := by
  refine single frame_congr_succR (by decide) ⟨by decide,rfl,by decide,?_,?_⟩ ?_
  · simp only [frame_congr_succR,List.forall_mem_cons,List.forall_mem_nil]
    decide
  · intro m ρ h _
    apply logical
    exact (logic m).ax_congr_succR hasWords h.2.1.1 h.1.1 h.1.2
  · rintro m a ⟨z,_,hz,x,_,hx,y,_,hy,he⟩
    refine ⟨env (extend (extend (extend (fun _ => m.R.word []) z) x) y),
      ⟨⟨hx,hy⟩,⟨⟨hz,hx⟩,⟨hz,hy⟩⟩⟩,?_,he⟩
    simp only [Scheme.sep,frame_congr_succR,List.forall_mem_cons,List.forall_mem_nil]
    exact by simp

private def frame_congr_leL : Scheme :=
  ⟨(.two .imp (.two .eq (.name 1) (.name 0)) (.two .imp (.two .le (.name 1) (.name 2)) (.two .le (.name 0) (.name 2)))),[]⟩

private theorem case_congr_leL : coversQuery congr_leLCase := by
  refine single frame_congr_leL (by decide) ⟨by decide,rfl,by decide,?_,?_⟩ ?_
  · simp only [frame_congr_leL,List.forall_mem_cons,List.forall_mem_nil]
    decide
  · intro m ρ h _
    apply logical
    exact (logic m).ax_congr_leL hasWords h.2.1.2 h.1.1 h.1.2
  · rintro m a ⟨z,_,hz,x,_,hx,y,_,hy,he⟩
    refine ⟨env (extend (extend (extend (fun _ => m.R.word []) z) x) y),
      ⟨⟨hx,hy⟩,⟨⟨hx,hz⟩,⟨hy,hz⟩⟩⟩,?_,he⟩
    simp only [Scheme.sep,frame_congr_leL,List.forall_mem_cons,List.forall_mem_nil]
    exact by simp

private def frame_congr_leR : Scheme :=
  ⟨(.two .imp (.two .eq (.name 1) (.name 0)) (.two .imp (.two .le (.name 2) (.name 1)) (.two .le (.name 2) (.name 0)))),[]⟩

private theorem case_congr_leR : coversQuery congr_leRCase := by
  refine single frame_congr_leR (by decide) ⟨by decide,rfl,by decide,?_,?_⟩ ?_
  · simp only [frame_congr_leR,List.forall_mem_cons,List.forall_mem_nil]
    decide
  · intro m ρ h _
    apply logical
    exact (logic m).ax_congr_leR hasWords h.2.1.1 h.1.1 h.1.2
  · rintro m a ⟨z,_,hz,x,_,hx,y,_,hy,he⟩
    refine ⟨env (extend (extend (extend (fun _ => m.R.word []) z) x) y),
      ⟨⟨hx,hy⟩,⟨⟨hz,hx⟩,⟨hz,hy⟩⟩⟩,?_,he⟩
    simp only [Scheme.sep,frame_congr_leR,List.forall_mem_cons,List.forall_mem_nil]
    exact by simp

private def frame_congr_addL : Scheme :=
  ⟨(.two .imp (.two .eq (.name 1) (.name 0)) (.two .imp (.three .add (.name 1) (.name 3) (.name 2)) (.three .add (.name 0) (.name 3) (.name 2)))),[]⟩

private theorem case_congr_addL : coversQuery congr_addLCase := by
  refine single frame_congr_addL (by decide) ⟨by decide,rfl,by decide,?_,?_⟩ ?_
  · simp only [frame_congr_addL,List.forall_mem_cons,List.forall_mem_nil]
    decide
  · intro m ρ h _
    apply logical
    exact (logic m).ax_congr_addL hasWords h.2.1.2.1 h.2.1.2.2 h.1.1 h.1.2
  · rintro m a ⟨z,_,hz,t,_,ht,x,_,hx,y,_,hy,he⟩
    refine ⟨env (extend (extend (extend (extend (fun _ => m.R.word []) z) t) x) y),
      ⟨⟨hx,hy⟩,⟨⟨hx,hz,ht⟩,⟨hy,hz,ht⟩⟩⟩,?_,he⟩
    simp only [Scheme.sep,frame_congr_addL,List.forall_mem_cons,List.forall_mem_nil]
    exact by simp

private def frame_congr_addM : Scheme :=
  ⟨(.two .imp (.two .eq (.name 1) (.name 0)) (.two .imp (.three .add (.name 3) (.name 1) (.name 2)) (.three .add (.name 3) (.name 0) (.name 2)))),[]⟩

private theorem case_congr_addM : coversQuery congr_addMCase := by
  refine single frame_congr_addM (by decide) ⟨by decide,rfl,by decide,?_,?_⟩ ?_
  · simp only [frame_congr_addM,List.forall_mem_cons,List.forall_mem_nil]
    decide
  · intro m ρ h _
    apply logical
    exact (logic m).ax_congr_addM hasWords h.2.1.1 h.2.1.2.2 h.1.1 h.1.2
  · rintro m a ⟨z,_,hz,t,_,ht,x,_,hx,y,_,hy,he⟩
    refine ⟨env (extend (extend (extend (extend (fun _ => m.R.word []) z) t) x) y),
      ⟨⟨hx,hy⟩,⟨⟨hz,hx,ht⟩,⟨hz,hy,ht⟩⟩⟩,?_,he⟩
    simp only [Scheme.sep,frame_congr_addM,List.forall_mem_cons,List.forall_mem_nil]
    exact by simp

private def frame_congr_addR : Scheme :=
  ⟨(.two .imp (.two .eq (.name 1) (.name 0)) (.two .imp (.three .add (.name 3) (.name 2) (.name 1)) (.three .add (.name 3) (.name 2) (.name 0)))),[]⟩

private theorem case_congr_addR : coversQuery congr_addRCase := by
  refine single frame_congr_addR (by decide) ⟨by decide,rfl,by decide,?_,?_⟩ ?_
  · simp only [frame_congr_addR,List.forall_mem_cons,List.forall_mem_nil]
    decide
  · intro m ρ h _
    apply logical
    exact (logic m).ax_congr_addR hasWords h.2.1.1 h.2.1.2.1 h.1.1 h.1.2
  · rintro m a ⟨z,_,hz,t,_,ht,x,_,hx,y,_,hy,he⟩
    refine ⟨env (extend (extend (extend (extend (fun _ => m.R.word []) z) t) x) y),
      ⟨⟨hx,hy⟩,⟨⟨hz,ht,hx⟩,⟨hz,ht,hy⟩⟩⟩,?_,he⟩
    simp only [Scheme.sep,frame_congr_addR,List.forall_mem_cons,List.forall_mem_nil]
    exact by simp

private def frame_congr_mulL : Scheme :=
  ⟨(.two .imp (.two .eq (.name 1) (.name 0)) (.two .imp (.three .mul (.name 1) (.name 3) (.name 2)) (.three .mul (.name 0) (.name 3) (.name 2)))),[]⟩

private theorem case_congr_mulL : coversQuery congr_mulLCase := by
  refine single frame_congr_mulL (by decide) ⟨by decide,rfl,by decide,?_,?_⟩ ?_
  · simp only [frame_congr_mulL,List.forall_mem_cons,List.forall_mem_nil]
    decide
  · intro m ρ h _
    apply logical
    exact (logic m).ax_congr_mulL hasWords h.2.1.2.1 h.2.1.2.2 h.1.1 h.1.2
  · rintro m a ⟨z,_,hz,t,_,ht,x,_,hx,y,_,hy,he⟩
    refine ⟨env (extend (extend (extend (extend (fun _ => m.R.word []) z) t) x) y),
      ⟨⟨hx,hy⟩,⟨⟨hx,hz,ht⟩,⟨hy,hz,ht⟩⟩⟩,?_,he⟩
    simp only [Scheme.sep,frame_congr_mulL,List.forall_mem_cons,List.forall_mem_nil]
    exact by simp

private def frame_congr_mulM : Scheme :=
  ⟨(.two .imp (.two .eq (.name 1) (.name 0)) (.two .imp (.three .mul (.name 3) (.name 1) (.name 2)) (.three .mul (.name 3) (.name 0) (.name 2)))),[]⟩

private theorem case_congr_mulM : coversQuery congr_mulMCase := by
  refine single frame_congr_mulM (by decide) ⟨by decide,rfl,by decide,?_,?_⟩ ?_
  · simp only [frame_congr_mulM,List.forall_mem_cons,List.forall_mem_nil]
    decide
  · intro m ρ h _
    apply logical
    exact (logic m).ax_congr_mulM hasWords h.2.1.1 h.2.1.2.2 h.1.1 h.1.2
  · rintro m a ⟨z,_,hz,t,_,ht,x,_,hx,y,_,hy,he⟩
    refine ⟨env (extend (extend (extend (extend (fun _ => m.R.word []) z) t) x) y),
      ⟨⟨hx,hy⟩,⟨⟨hz,hx,ht⟩,⟨hz,hy,ht⟩⟩⟩,?_,he⟩
    simp only [Scheme.sep,frame_congr_mulM,List.forall_mem_cons,List.forall_mem_nil]
    exact by simp

private def frame_congr_mulR : Scheme :=
  ⟨(.two .imp (.two .eq (.name 1) (.name 0)) (.two .imp (.three .mul (.name 3) (.name 2) (.name 1)) (.three .mul (.name 3) (.name 2) (.name 0)))),[]⟩

private theorem case_congr_mulR : coversQuery congr_mulRCase := by
  refine single frame_congr_mulR (by decide) ⟨by decide,rfl,by decide,?_,?_⟩ ?_
  · simp only [frame_congr_mulR,List.forall_mem_cons,List.forall_mem_nil]
    decide
  · intro m ρ h _
    apply logical
    exact (logic m).ax_congr_mulR hasWords h.2.1.1 h.2.1.2.1 h.1.1 h.1.2
  · rintro m a ⟨z,_,hz,t,_,ht,x,_,hx,y,_,hy,he⟩
    refine ⟨env (extend (extend (extend (extend (fun _ => m.R.word []) z) t) x) y),
      ⟨⟨hx,hy⟩,⟨⟨hz,ht,hx⟩,⟨hz,ht,hy⟩⟩⟩,?_,he⟩
    simp only [Scheme.sep,frame_congr_mulR,List.forall_mem_cons,List.forall_mem_nil]
    exact by simp

private theorem group_congruence : coversQuery congruence :=
  (combine case_congr_zero (combine case_congr_succL (combine case_congr_succR (combine case_congr_leL (combine case_congr_leR (combine case_congr_addL (combine case_congr_addM (combine case_congr_addR (combine case_congr_mulL (combine case_congr_mulM case_congr_mulR))))))))))

private def frame_vac_eq : Scheme :=
  ⟨(.two .imp (.two .eq (.name 2) (.name 1)) (.two .all (.name 0) (.two .eq (.name 2) (.name 1)))),[(0,2),(0,1)]⟩

private theorem case_vac_eq : coversQuery vac_eqCase := by
  refine single frame_vac_eq (by decide) ⟨by decide,rfl,by decide,?_,?_⟩ ?_
  · simp only [frame_vac_eq,List.forall_mem_cons,List.forall_mem_nil]
    decide
  · intro m ρ h sep
    apply logical
    exact (logic m).ax_vac_eq hasWords h.1.1 h.1.2 h.2.1
      (sep (0,2) (by simp [frame_vac_eq]))
      (sep (0,1) (by simp [frame_vac_eq]))
  · rintro m a ⟨y,_,hy,z,_,hz,x,_,hx,⟨hxy,hxz⟩,he⟩
    refine ⟨env (extend (extend (extend (fun _ => m.R.word []) y) z) x),
      ⟨⟨hy,hz⟩,⟨hx,⟨hy,hz⟩⟩⟩,?_,he⟩
    simp only [Scheme.sep,frame_vac_eq,List.forall_mem_cons,List.forall_mem_nil]
    exact ⟨hxy,hxz,by simp⟩

private def frame_vac_zero : Scheme :=
  ⟨(.two .imp (.one .zero (.name 1)) (.two .all (.name 0) (.one .zero (.name 1)))),[(0,1)]⟩

private theorem case_vac_zero : coversQuery vac_zeroCase := by
  refine single frame_vac_zero (by decide) ⟨by decide,rfl,by decide,?_,?_⟩ ?_
  · simp only [frame_vac_zero,List.forall_mem_cons,List.forall_mem_nil]
    decide
  · intro m ρ h sep
    apply logical
    exact (logic m).ax_vac_zero hasWords h.1 h.2.1
      (sep (0,1) (by simp [frame_vac_zero]))
  · rintro m a ⟨y,_,hy,x,_,hx,hxy,he⟩
    refine ⟨env (extend (extend (fun _ => m.R.word []) y) x),
      ⟨hy,⟨hx,hy⟩⟩,?_,he⟩
    simp only [Scheme.sep,frame_vac_zero,List.forall_mem_cons,List.forall_mem_nil]
    exact ⟨hxy,by simp⟩

private def frame_vac_succ : Scheme :=
  ⟨(.two .imp (.two .succ (.name 2) (.name 1)) (.two .all (.name 0) (.two .succ (.name 2) (.name 1)))),[(0,2),(0,1)]⟩

private theorem case_vac_succ : coversQuery vac_succCase := by
  refine single frame_vac_succ (by decide) ⟨by decide,rfl,by decide,?_,?_⟩ ?_
  · simp only [frame_vac_succ,List.forall_mem_cons,List.forall_mem_nil]
    decide
  · intro m ρ h sep
    apply logical
    exact (logic m).ax_vac_succ hasWords h.1.1 h.1.2 h.2.1
      (sep (0,2) (by simp [frame_vac_succ]))
      (sep (0,1) (by simp [frame_vac_succ]))
  · rintro m a ⟨y,_,hy,z,_,hz,x,_,hx,⟨hxy,hxz⟩,he⟩
    refine ⟨env (extend (extend (extend (fun _ => m.R.word []) y) z) x),
      ⟨⟨hy,hz⟩,⟨hx,⟨hy,hz⟩⟩⟩,?_,he⟩
    simp only [Scheme.sep,frame_vac_succ,List.forall_mem_cons,List.forall_mem_nil]
    exact ⟨hxy,hxz,by simp⟩

private def frame_vac_add : Scheme :=
  ⟨(.two .imp (.three .add (.name 3) (.name 2) (.name 1)) (.two .all (.name 0) (.three .add (.name 3) (.name 2) (.name 1)))),[(0,3),(0,2),(0,1)]⟩

private theorem case_vac_add : coversQuery vac_addCase := by
  refine single frame_vac_add (by decide) ⟨by decide,rfl,by decide,?_,?_⟩ ?_
  · simp only [frame_vac_add,List.forall_mem_cons,List.forall_mem_nil]
    decide
  · intro m ρ h sep
    apply logical
    exact (logic m).ax_vac_add hasWords h.1.1 h.1.2.1 h.1.2.2 h.2.1
      (sep (0,3) (by simp [frame_vac_add]))
      (sep (0,2) (by simp [frame_vac_add]))
      (sep (0,1) (by simp [frame_vac_add]))
  · rintro m a ⟨y,_,hy,z,_,hz,t,_,ht,x,_,hx,⟨hxy,hxz,hxt⟩,he⟩
    refine ⟨env (extend (extend (extend (extend (fun _ => m.R.word []) y) z) t) x),
      ⟨⟨hy,hz,ht⟩,⟨hx,⟨hy,hz,ht⟩⟩⟩,?_,he⟩
    simp only [Scheme.sep,frame_vac_add,List.forall_mem_cons,List.forall_mem_nil]
    exact ⟨hxy,hxz,hxt,by simp⟩

private def frame_vac_mul : Scheme :=
  ⟨(.two .imp (.three .mul (.name 3) (.name 2) (.name 1)) (.two .all (.name 0) (.three .mul (.name 3) (.name 2) (.name 1)))),[(0,3),(0,2),(0,1)]⟩

private theorem case_vac_mul : coversQuery vac_mulCase := by
  refine single frame_vac_mul (by decide) ⟨by decide,rfl,by decide,?_,?_⟩ ?_
  · simp only [frame_vac_mul,List.forall_mem_cons,List.forall_mem_nil]
    decide
  · intro m ρ h sep
    apply logical
    exact (logic m).ax_vac_mul hasWords h.1.1 h.1.2.1 h.1.2.2 h.2.1
      (sep (0,3) (by simp [frame_vac_mul]))
      (sep (0,2) (by simp [frame_vac_mul]))
      (sep (0,1) (by simp [frame_vac_mul]))
  · rintro m a ⟨y,_,hy,z,_,hz,t,_,ht,x,_,hx,⟨hxy,hxz,hxt⟩,he⟩
    refine ⟨env (extend (extend (extend (extend (fun _ => m.R.word []) y) z) t) x),
      ⟨⟨hy,hz,ht⟩,⟨hx,⟨hy,hz,ht⟩⟩⟩,?_,he⟩
    simp only [Scheme.sep,frame_vac_mul,List.forall_mem_cons,List.forall_mem_nil]
    exact ⟨hxy,hxz,hxt,by simp⟩

private def frame_vac_le : Scheme :=
  ⟨(.two .imp (.two .le (.name 2) (.name 1)) (.two .all (.name 0) (.two .le (.name 2) (.name 1)))),[(0,2),(0,1)]⟩

private theorem case_vac_le : coversQuery vac_leCase := by
  refine single frame_vac_le (by decide) ⟨by decide,rfl,by decide,?_,?_⟩ ?_
  · simp only [frame_vac_le,List.forall_mem_cons,List.forall_mem_nil]
    decide
  · intro m ρ h sep
    apply logical
    exact (logic m).ax_vac_le hasWords h.1.1 h.1.2 h.2.1
      (sep (0,2) (by simp [frame_vac_le]))
      (sep (0,1) (by simp [frame_vac_le]))
  · rintro m a ⟨y,_,hy,z,_,hz,x,_,hx,⟨hxy,hxz⟩,he⟩
    refine ⟨env (extend (extend (extend (fun _ => m.R.word []) y) z) x),
      ⟨⟨hy,hz⟩,⟨hx,⟨hy,hz⟩⟩⟩,?_,he⟩
    simp only [Scheme.sep,frame_vac_le,List.forall_mem_cons,List.forall_mem_nil]
    exact ⟨hxy,hxz,by simp⟩

private theorem group_vacuity : coversQuery vacuity :=
  (combine case_vac_eq (combine case_vac_zero (combine case_vac_succ (combine case_vac_add (combine case_vac_mul case_vac_le)))))

theorem tight_schemes :
    ∃ schemes : List Scheme, (∀ s ∈ schemes, s.good ∧ s.root.opaqueBody) ∧
      (∀ {m : World} {a : m.R.Word}, (labels m).ax a →
        (∃ B ∈ T0.axioms, a = m.R.word (word B)) ∨
          ∃ s ∈ schemes, ∃ ρ : Env m, s.root.checks ρ ∧ s.sep ρ ∧ s.root.eval ρ = a) :=
  by
  have v : coversQuery (Blocks.Parser.queries .pind) :=
    (combine group_propositional (combine group_quantifier (combine group_other (combine group_congruence (combine group_vacuity basic)))))

  obtain ⟨xs,g,f⟩ := v
  exact ⟨xs,g,fun ha => f (exact_ax.mp ha)⟩

theorem schemes :
    ∃ schemes : List Scheme, (∀ s ∈ schemes, s.good) ∧
      (∀ {m : World} {a : m.R.Word}, (labels m).ax a →
        (∃ B ∈ T0.axioms, a = m.R.word (word B)) ∨
          ∃ s ∈ schemes, ∃ ρ : Env m, s.root.checks ρ ∧ s.sep ρ ∧ s.root.eval ρ = a) :=
  by
  obtain ⟨xs,e,h⟩ := tight_schemes
  exact ⟨xs,fun s g => (e s g).1,h⟩

namespace Term
open Grammar
variable {m : World} {ρ : Env m} {r : Term}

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

end Term

theorem formed {m : World} {a : m.R.Word} (h : (labels m).ax a) :
    Grammar.tallies.form m a := by
  obtain ⟨_,q,k⟩ := schemes
  rcases k h with ⟨B,_,rfl⟩|⟨s,u,ρ,g,_,rfl⟩
  · exact Grammar.tallies.form_word _
  have f := Term.kind (q s u).1 g
  simpa only [Term.Kind,(q s u).2.1,if_true] using f

end
end SIT.Sharp.Recast.Axiom

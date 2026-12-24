import SIT.SharpNodeRule
import SIT.SharpMatrixLaws

/-! # The local constructor certificate bank

There are three argument positions. Unused positions can be repetitions
of an actual child. A guarded universal matrix is handled separately.
-/
namespace SIT.Sharp.Node.Plain
open Form Semantics Grammar MatrixScan Words
open Syntax (Quiet)
open Patterns (chain)
noncomputable section
variable {m : World}
abbrev J := Fin 3
abbrev F := Form J
def tags : List Tok := [.zero,.eq,.succ,.le,.add,.mul]
def payload {m : World} (d : Tok) (w : J → m.R.Word) :=
  match (slots d).length with
  | 1 => w 0
  | 2 => w 0 ⋄ w 1
  | _ => w 0 ⋄ w 1 ⋄ w 2

def wordOf {m : World} (d : Tok) (w : J → m.R.Word) :=
  m.R.word [d] ⋄ payload d w

variable {w : J → m.R.Word}
def raw (d : Tok) : F :=
  match (slots d).length with
  | 1 => ex 2 (conj (ctor1 d).body.embed (hole 0 2))
  | 2 => ex 2 (ex 3 (conj (ctor d).body.embed (conj (hole 0 2) (hole 1 3))))
  | _ => ex 2 (ex 3 (ex 4 (conj (ctor3 d).body.embed
      (conj (hole 0 2) (conj (hole 1 3) (hole 2 4))))))

theorem raw_wf (d : Tok) : (raw d).WF := by
  unfold raw
  split
  · exact ⟨(Aux.wf_embed _).mpr (ctor1 d).wf,trivial⟩
  · exact ⟨(Aux.wf_embed _).mpr (ctor d).wf,trivial,trivial⟩
  · exact ⟨(Aux.wf_embed _).mpr (ctor3 d).wf,trivial,trivial,trivial⟩

private theorem fresh_embed {a : Fm} {j : Nat} (h : a.Fresh j) : (a.embed : F).Fresh j := by
  unfold embed
  induction a with
  | hole i => cases i
  | all _ _ ih => exact Or.imp_right ih h
  | bd _ _ _ ih => exact ⟨h.1,Or.imp_right ih h.2⟩
  | _ => simp_all [subst,Fresh]

theorem fresh (d : Tok) {j : Nat} (hj : j ≠ 0) : (raw d).Fresh j := by
  by_cases a : j = 2
  · unfold raw; split <;> exact Or.inl a
  unfold raw
  split
  · exact Or.inr ⟨fresh_embed ((ctor1 d).fresh _ (by simp [hj,a])),a⟩
  · by_cases b : j = 3
    · exact Or.inr (Or.inl b)
    exact Or.inr (Or.inr ⟨fresh_embed ((ctor d).fresh _ (by simp [hj,a,b])),a,b⟩)
  · by_cases b : j = 3
    · exact Or.inr (Or.inl b)
    by_cases c : j = 4
    · exact Or.inr (Or.inr (Or.inl c))
    exact Or.inr (Or.inr (Or.inr ⟨fresh_embed ((ctor3 d).fresh _ (by simp [hj,a,b,c])),a,b,c⟩))

theorem sat_raw (d : Tok) {U : J → m.D → Prop} (u : ∀ j a, U j a ↔ a = (w j).code) (σ : Val m.D) :
    Aux.sat m.M U σ (raw d) ↔ σ 0 = (wordOf d w).code := by
  unfold raw wordOf payload
  split <;> simp only [Aux.sat_ex,Aux.sat_conj,Aux.sat,Aux.sat_embed,(ctor1 d).sat m,
    (ctor d).sat m,(ctor3 d).sat m,G1,G2,G3,u,set_self,set_other (by decide : 0 ≠ 2),
    set_other (by decide : 0 ≠ 3),set_other (by decide : 0 ≠ 4),
    set_other (by decide : 2 ≠ 3),set_other (by decide : 2 ≠ 4),set_other (by decide : 3 ≠ 4)]
  · constructor
    · rintro ⟨_,⟨a,h,e⟩,rfl⟩
      exact e.symm.trans (by rw [FragWord.Word.code_inj m.ind h])
    · exact fun e => ⟨_,⟨_,rfl,e.symm⟩,rfl⟩
  · constructor
    · rintro ⟨_,_,⟨a,b,h,k,e⟩,rfl,rfl⟩
      rw [FragWord.Word.code_inj m.ind h,FragWord.Word.code_inj m.ind k] at e
      exact e.symm
    · exact fun e => ⟨_,_,⟨_,_,rfl,rfl,e.symm⟩,rfl,rfl⟩
  · constructor
    · rintro ⟨_,_,_,⟨a,b,c,h,k,l,e⟩,rfl,rfl,rfl⟩
      rw [FragWord.Word.code_inj m.ind h,FragWord.Word.code_inj m.ind k,FragWord.Word.code_inj m.ind l] at e
      exact e.symm
    · exact fun e => ⟨_,_,_,⟨_,_,_,rfl,rfl,rfl,e.symm⟩,rfl,rfl,rfl⟩

def allowed (d : Tok) (b : Bool) :=
  d ∈ formTags ∧ (b → d ≠ .all ∧ d ≠ .bd)

def request (b : Bool) : Field := if b then .matrix else .formula
def need (d : Tok) (b : Bool) (j : J) : Field :=
  match d with
  | .imp | .iff | .neg => request b
  | .all => if j = 1 then .formula else .name
  | .bd => if j = 2 then .formula else .name
  | _ => if b then .clear else .name

private theorem atom_form {d : Tok} (h : d ∈ tags) (u : ∀ j, (w j).isName) :
    tallies.form m (wordOf d w) := by
  simp [tags] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl
  · exact tallies.form_zero (u 0)
  · exact tallies.form_eq (u 0) (u 1)
  · exact tallies.form_succ (u 0) (u 1)
  · exact tallies.form_le (u 0) (u 1)
  · exact tallies.form_add (u 0) (u 1) (u 2)
  · exact tallies.form_mul (u 0) (u 1) (u 2)

private theorem atom_matrix {d : Tok} (h : d ∈ tags)
    (u : ∀ j, Field.valid .clear m (w j)) :
    Field.valid .matrix m (wordOf d w) := by
  have v (j) : (w j).isName := (u j).1
  have a (j) := (Absent.name_iff (v j)).mpr (u j).2
  have ht : d ≠ .tick := by simp [tags] at h; rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  have hb : d ≠ .bd := by simp [tags] at h; rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  have ha : d ≠ .all := by simp [tags] at h; rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  refine ⟨atom_form h v,?_,?_,?_⟩
  · rw [wordOf,WellBounds.tag hb]
    unfold payload
    split
    · exact WellBounds.name (v 0)
    · exact (WellBounds.cat_iff (Closed.name (v 0))).mpr
        ⟨WellBounds.name (v 0),WellBounds.name (v 1)⟩
    · exact (WellBounds.cat_iff (Closed.name (v 0))).mpr
        ⟨WellBounds.name (v 0),(WellBounds.cat_iff (Closed.name (v 1))).mpr
          ⟨WellBounds.name (v 1),WellBounds.name (v 2)⟩⟩
  · refine (Absent.cat_iff (Ends.token ht)).mpr ⟨Absent.token ht,?_⟩
    unfold payload
    split
    · exact a 0
    · exact (Absent.cat_iff (Ends.name (v 0))).mpr ⟨a 0,a 1⟩
    · exact (Absent.cat_iff (Ends.name (v 0))).mpr
        ⟨a 0,(Absent.cat_iff (Ends.name (v 1))).mpr ⟨a 1,a 2⟩⟩
  · refine Quiet.pass ((Quiet.tag _ ha hb).cat ?_)
    unfold payload
    split
    · exact Quiet.name (v 0)
    · exact (Quiet.name (v 0)).cat (Quiet.name (v 1))
    · exact (Quiet.name (v 0)).cat ((Quiet.name (v 1)).cat (Quiet.name (v 2)))

theorem valid {d : Tok} {b : Bool} (h : allowed d b)
    (u : ∀ j, (need d b j).valid m (w j)) : (request b).valid m (wordOf d w) := by
  obtain ⟨tag,side⟩ := h
  have cut : d ∈ tags ∨ d = .imp ∨ d = .neg ∨ d = .iff ∨ d = .all ∨ d = .bd := by
    cases d <;> simp_all [formTags,tags]
  rcases cut with hd|rfl|rfl|rfl|rfl|rfl
  · have k (j) : need d b j = if b then .clear else .name := by
      simp [tags] at hd
      rcases hd with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
    simp only [k] at u
    cases b
    · exact atom_form hd u
    · exact atom_matrix hd u
  · cases b
    · exact tallies.form_imp (u 0) (u 1)
    · exact (Syntax.matrix_imp (u 0).1 (u 1).1).mpr ⟨u 0,u 1⟩
  · cases b
    · exact tallies.form_neg (u 0)
    · exact (Syntax.matrix_neg (u 0).1).mpr (u 0)
  · cases b
    · exact tallies.form_iff_tag (u 0) (u 1)
    · exact (Syntax.matrix_equiv (u 0).1 (u 1).1).mpr ⟨u 0,u 1⟩
  · cases b
    · exact tallies.form_all (u 0) (u 1)
    · exact ((side rfl).1 rfl).elim
  · cases b
    · exact tallies.form_bd (u 0) (u 1) (u 2)
    · exact ((side rfl).2 rfl).elim

def premises (d : Tok) (b : Bool) : List F :=
  [(need d b 0).atLetter 0,(need d b 1).atLetter 1,(need d b 2).atLetter 2]

theorem proof {d : Tok} {b : Bool} (h : allowed d b) :
    FragCalc.Provable T0.allowed T0.axioms
      (chain (premises d b) ((request b).fact (raw d))) := by
  refine Ordinary.complete_aux ⟨Field.wf ..,Field.wf ..,Field.wf ..,Field.wf_fact _ (raw_wf d)⟩ ?_
  intro m U σ x y z
  have t (j : J) : State m (need d b j).valid (U j) := by
    apply (Field.sat _ U σ j).mp
    rcases (by decide : ∀ j : J, j = 0 ∨ j = 1 ∨ j = 2) j with rfl|rfl|rfl <;> assumption
  let w (j : J) := Classical.choose (t j).extract
  have g (j) : (need d b j).valid m (w j) ∧ ∀ a, U j a ↔ a = (w j).code :=
    Classical.choose_spec (t j).extract
  exact Field.sat_fact _ σ (valid h (fun j => (g j).1)) (sat_raw _ (fun j => (g j).2))

def prior (W : List Nat) (j : J) := (fol J).prefix W (hole j 0)
def inputs (W : List Nat) (d : Tok) (b : Bool) :=
  [(need d b 0).fact (prior W 0),(need d b 1).fact (prior W 1),(need d b 2).fact (prior W 2)]
def output (W : List Nat) (d : Tok) (b : Bool) := (request b).fact (wrapped W (raw d))

theorem literal {d : Tok} {b : Bool} (h : allowed d b) :
    Ready (fun W => ∃ ds, Syntax.Works (inputs W d b) (output W d b) ds) := by
  obtain ⟨xs,g⟩ := script 0 _ _ _ (raw_wf _) (fun _ => fresh _) (proof h)
  refine ⟨xs,?_⟩
  intro W hw k
  obtain ⟨ds,r⟩ := g W hw k
  simp only [premises,List.map_cons,List.map_nil,Field.sub] at r
  exact ⟨ds,r⟩

end
end SIT.Sharp.Node.Plain

import Bridge.CertRead

/-!
# Discharging the actual child premises

The argument uses the local description table entry, formation and
matrix certificates of earlier rows, and typed names at this row.
It never quantifies over proofs of arbitrary child descriptions.
-/
namespace SIT.Sharp.Recast.CertTape.Local
variable [View]
open FragDef FragLengthGraph Grammar Words Node MatrixScan
open Recast.Names (wrappedWord)
open Node.Plain (J need wordOf)
noncomputable section
variable {m : World} {p B q : m.R.Word} {d : Nat} {W : List Nat}
    {u : Build.Data p d W} {t : Tok} {j : J} {x f : Triple m} {b : Bool}

theorem Args.invert (h : Args u B t x f) (ok : Plain.allowed t b)
    (mat : b → (Syntax.exam m).matrix B) (i : J) :
    (kind t i = false ∧ need t b i ∈ Projection.requests ∧ (need t b i).valid m (x i)) ∨
    (kind t i = true ∧ need t b i = Plain.request b ∧
      (∃ k, Mark.child k B (x i)) ∧ (b → (Syntax.exam m).matrix (x i))) := by
  obtain ⟨tag,rfl,pad,inp⟩ := h
  have eq (j : J) (e : kind t j = false) : (x j).isName := by
    have g := inp j; rw [e] at g; exact g.1
  have form (j : J) (e : kind t j = true) : tallies.form m (x j) := by
    have g := inp j; rw [e] at g; exact g.1
  have cut : t ∈ Plain.tags ∨ t = .neg ∨ t = .imp ∨ t = .iff ∨ t = .all ∨ t = .bd := by
    cases t <;> simp_all [formTags,Plain.tags]
  rcases cut with atom|rfl|rfl|rfl|rfl|rfl
  · have e (i : J) : kind t i = false ∧ need t b i = if b then .clear else .name := by
      simp [Plain.tags] at atom
      rcases atom with rfl|rfl|rfl|rfl|rfl|rfl <;> exact ⟨rfl,rfl⟩
    have a (j) := eq j (e j).1
    refine Or.inl ⟨(e i).1,?_,?_⟩
    · rw [(e i).2]; cases b <;> decide
    rw [(e i).2]
    cases b
    · exact a i
    refine ⟨a i,(Absent.name_iff (a i)).mp ?_⟩
    have f : Absent (wordOf t x) := (mat rfl).2.2.1
    have ht : t ≠ .tick := by simp [Plain.tags] at atom; rcases atom with rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    have v := ((Absent.cat_iff (Ends.token ht)).mp f).2
    rcases count tag with ⟨r,_⟩|⟨r,_⟩|r <;> unfold Plain.payload at v <;> rw [r] at v
    · have z : x i = x 0 := by
        rcases ix i with rfl|rfl|rfl
        · rfl
        · exact pad _ (by simp only [r,List.length_cons,List.length_nil]; decide)
        · exact pad _ (by simp only [r,List.length_cons,List.length_nil]; decide)
      rw [z]; exact v
    · obtain ⟨a,b⟩ := (Absent.cat_iff (Ends.name (a 0))).mp v
      rcases ix i with rfl|rfl|rfl
      · exact a
      · exact b
      · rw [pad 2 (by simp only [r,List.length_cons,List.length_nil]; decide)]
        exact a
    obtain ⟨p,y⟩ := (Absent.cat_iff (Ends.name (a 0))).mp v
    obtain ⟨r,s⟩ := (Absent.cat_iff (Ends.name (a 1))).mp y
    rcases ix i with rfl|rfl|rfl <;> assumption
  · have ha := form 0 rfl
    have e : x i = x 0 := by
      rcases ix i with rfl|rfl|rfl
      · rfl
      · exact pad 1 (by decide)
      · exact pad 2 (by decide)
    rw [e]
    exact Or.inr ⟨rfl,rfl,⟨false,Mark.neg_child ha⟩,
      fun hb => (Syntax.matrix_neg ha).mp (mat hb)⟩
  · have ha := form 0 rfl
    have hb := form 1 rfl
    have g (z : b = true) := (Syntax.matrix_imp (L:=lengthF) ha hb).mp (mat z)
    refine Or.inr ⟨rfl,rfl,?_⟩
    rcases ix i with rfl|rfl|rfl
    · exact ⟨⟨false,Mark.imp_child ha hb false⟩,fun z => (g z).1⟩
    · exact ⟨⟨true,Mark.imp_child ha hb true⟩,fun z => (g z).2⟩
    · rw [pad 2 (by decide)]
      exact ⟨⟨false,Mark.imp_child ha hb false⟩,fun z => (g z).1⟩
  · have ha := form 0 rfl
    have hb := form 1 rfl
    have g (z : b = true) := (Syntax.matrix_equiv (L:=lengthF) ha hb).mp (mat z)
    refine Or.inr ⟨rfl,rfl,?_⟩
    rcases ix i with rfl|rfl|rfl
    · exact ⟨⟨false,Mark.iff_child ha hb false⟩,fun z => (g z).1⟩
    · exact ⟨⟨true,Mark.iff_child ha hb true⟩,fun z => (g z).2⟩
    · rw [pad 2 (by decide)]
      exact ⟨⟨false,Mark.iff_child ha hb false⟩,fun z => (g z).1⟩
  · have no (h : b = true) := (ok.2 h).1 rfl
    have e : b = false := Bool.eq_false_iff.mpr no
    subst b
    rcases ix i with rfl|rfl|rfl
    · exact Or.inl ⟨rfl,by decide,eq 0 rfl⟩
    · exact Or.inr ⟨rfl,rfl,⟨false,Mark.all_child (eq 0 rfl) (form 1 rfl)⟩,fun h => (no h).elim⟩
    · exact Or.inl ⟨rfl,by decide,eq 2 rfl⟩
  · have no (h : b = true) := (ok.2 h).2 rfl
    have e : b = false := Bool.eq_false_iff.mpr no
    subst b
    rcases ix i with rfl|rfl|rfl
    · exact Or.inl ⟨rfl,by decide,eq 0 rfl⟩
    · exact Or.inl ⟨rfl,by decide,eq 1 rfl⟩
    · exact Or.inr ⟨rfl,rfl,⟨false,Mark.bd_child (eq 0 rfl) (eq 1 rfl) (form 2 rfl)⟩,
        fun h => (no h).elim⟩

theorem Args.run (h : Args u B t x f) (mark : Mark.marked lengthF p d B)
    (P : Library W) (ok : Plain.allowed t b) (mat : b → (Syntax.exam m).matrix B)
    (hq : ValidPrefix q) (early : prior u B q) (names : ReadyNames u B q) :
    m.stream.accept (Recast.labels m) (q ⋄ Syntax.block f (P.plain.rows t b))
      ((Plain.request b).line (u.term B)) := by
  rw [h.term mark]
  apply P.plain.run ok hq (fun i => (h.2.2.2 i).valid)
  intro i
  have r := h.2.2.2 i
  rcases h.invert ok mat i with ⟨e,k,v⟩|⟨e,k,⟨a,ch⟩,v⟩
  · rw [e] at r
    exact names _ _ _ h i e r.2 _ k v
  rw [e] at r
  have le : m.R.LT (m.h.size (x i)) (m.h.size B) :=
    fun hl => Mark.child_shorter ch ((size_le ..).mp hl)
  have g := early _ (Or.inr ⟨_,mark,a,ch⟩) le
  rw [k,← u.term_eq r.2]
  cases b
  · exact g.1
  · exact g.2 (v rfl)

end
end SIT.Sharp.Recast.CertTape.Local

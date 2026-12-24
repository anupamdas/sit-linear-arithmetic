import Bridge.CertLocal

/-! # Determinism and literal output of local constructor operands -/
namespace SIT.Sharp.Recast.CertTape.Local
variable [View]
open FragDef FragLengthGraph Grammar Words Node
open Recast.Names (wrappedWord)
open Node.Plain (J need wordOf)
open FragCheck.Pattern (Occurs)
noncomputable section
variable {m : World} {p B q : m.R.Word} {d : Nat} {W : List Nat}
    {u : Build.Data p d W} {t s : Tok} {j : J} {x f y g : Triple m}

theorem Args.unique (h : Args u B t x f) (r : Args u B s y g) :
    t=s ∧ x=y ∧ f=g := by
  obtain ⟨tag,eq,a,b⟩ := h
  obtain ⟨_,e,c,l⟩ := r
  obtain ⟨head,body⟩ := FragWord.Word.same_cut m.ind (eq.symm.trans e) rfl
  cases (List.cons.inj (m.R.word_inj head)).1
  have k : x=y := by
    unfold Plain.payload at body
    rcases count tag with ⟨e,_⟩|⟨e,_⟩|e <;> simp only [e,List.length_cons,List.length_nil] at body
    · have h0 : x 0 = y 0 := body
      funext i
      rcases ix i with rfl|rfl|rfl
      · exact h0
      · exact (a 1 (by simp only [e,List.length_cons,List.length_nil] <;> decide)).trans (h0.trans (c 1 (by simp only [e,List.length_cons,List.length_nil] <;> decide)).symm)
      · exact (a 2 (by simp only [e,List.length_cons,List.length_nil] <;> decide)).trans (h0.trans (c 2 (by simp only [e,List.length_cons,List.length_nil] <;> decide)).symm)
    · obtain ⟨h0,h1⟩ := (b 0).prefix (l 0) body
      funext i
      rcases ix i with rfl|rfl|rfl
      · exact h0
      · exact h1
      · exact (a 2 (by simp only [e,List.length_cons,List.length_nil] <;> decide)).trans (h0.trans (c 2 (by simp only [e,List.length_cons,List.length_nil] <;> decide)).symm)
    · obtain ⟨h0,h12⟩ := (b 0).prefix (l 0) body
      obtain ⟨h1,h2⟩ := (b 1).prefix (l 1) h12
      funext i
      rcases ix i with rfl|rfl|rfl <;> assumption
  subst y
  exact ⟨rfl,rfl,funext (fun i => (b i).unique (l i))⟩

theorem Args.occurs (h : Args u B t x f) (i : J) : Occurs m.stream (x i) B := by
  obtain ⟨tag,rfl,a,_⟩ := h
  apply Occurs.right
  unfold Plain.payload
  rcases count tag with ⟨e,_⟩|⟨e,_⟩|e <;> rw [e]
  · have z : x i = x 0 := by
      rcases ix i with rfl|rfl|rfl
      · rfl
      · exact a 1 (by simp only [e,List.length_cons,List.length_nil] <;> decide)
      · exact a 2 (by simp only [e,List.length_cons,List.length_nil] <;> decide)
    rw [z]
    exact .self ..
  · rcases ix i with rfl|rfl|rfl
    · exact (Occurs.self ..).left _
    · exact (Occurs.self ..).right _
    · rw [a 2 (by simp only [e,List.length_cons,List.length_nil] <;> decide)]
      exact (Occurs.self ..).left _
  · rcases ix i with rfl|rfl|rfl
    · exact (Occurs.self ..).left _
    · exact ((Occurs.self ..).left _).right _
    · exact ((Occurs.self ..).right _).right _

theorem Args.term (h : Args u B t x f) (mark : Mark.marked lengthF p d B) :
    u.term B = Plain.assembled W t (fun j => wrappedWord W (f j)) := by
  obtain ⟨tag,rfl,_,l⟩ := h
  apply u.marked_eq mark
  refine ⟨t,tag,_,_,rfl,rfl,?_⟩
  rcases count tag with ⟨e,_⟩|⟨e,_⟩|e <;> unfold Plain.payload Plain.operands <;> rw [e]
  · refine ⟨x 0,m.stream.empty,(rightId _).symm,_,m.stream.empty,?_,l 0,rfl,rfl⟩
    rw [rightId]; rfl
  · refine ⟨x 0,x 1,rfl,_,_,rfl,l 0,x 1,m.stream.empty,(rightId _).symm,_,
      m.stream.empty,?_,l 1,rfl,rfl⟩
    rw [rightId]; rfl
  · refine ⟨x 0,_,rfl,_,_,rfl,l 0,x 1,x 2,rfl,_,_,rfl,l 1,x 2,m.stream.empty,
      (rightId _).symm,_,m.stream.empty,?_,l 2,rfl,rfl⟩
    rw [rightId]; rfl

theorem Args.pad (h : Args u B t x f) (i : J) (le : (slots t).length ≤ i.val) : f i=f 0 := by
  have g := h.2.2.2 i
  have k : kind t i = kind t 0 := by
    rcases count h.1 with ⟨e,a,b⟩|⟨e,b⟩|e <;> rw [e] at le <;>
      rcases ix i with rfl|rfl|rfl <;> first | rfl | assumption | contradiction
  rw [k,h.2.2.1 i le] at g
  exact g.unique (h.2.2.2 0)

theorem Args.fits (h : Args u B t x f) (mark : Mark.marked lengthF p d B) (i : J) :
    m.M.le (f i).scale (u.term B).scale := by
  rw [h.term mark]
  apply m.R.trans _ (FragWord.Word.right_le_cat_scale m.ind _ _)
  unfold Plain.operands
  have le (i : J) : m.M.le (f i).scale (wrappedWord W (f i)).scale :=
    FragWord.Word.right_le_cat_scale m.ind _ _
  have left (v r s : m.R.Word) (h : m.M.le v.scale r.scale) : m.M.le v.scale (r ⋄ s).scale :=
    m.R.trans h (FragWord.Word.left_le_cat_scale m.ind _ _)
  have right (v r s : m.R.Word) (h : m.M.le v.scale s.scale) : m.M.le v.scale (r ⋄ s).scale :=
    m.R.trans h (FragWord.Word.right_le_cat_scale m.ind _ _)
  rcases count h.1 with ⟨e,_⟩|⟨e,_⟩|e <;> rw [e] <;> rcases ix i with rfl|rfl|rfl
  · exact right _ _ _ (le 0)
  · rw [h.pad 1 (by simp only [e,List.length_cons,List.length_nil] <;> decide)]; exact right _ _ _ (le 0)
  · rw [h.pad 2 (by simp only [e,List.length_cons,List.length_nil] <;> decide)]; exact right _ _ _ (le 0)
  · exact right _ _ _ (left _ _ _ (le 0))
  · exact right _ _ _ (right _ _ _ (right _ _ _ (le 1)))
  · rw [h.pad 2 (by simp only [e,List.length_cons,List.length_nil] <;> decide)]; exact right _ _ _ (left _ _ _ (le 0))
  · exact right _ _ _ (left _ _ _ (le 0))
  · exact right _ _ _ (right _ _ _ (right _ _ _ (left _ _ _ (le 1))))
  · exact right _ _ _ (right _ _ _ (right _ _ _ (right _ _ _ (right _ _ _ (le 2)))))

end
end SIT.Sharp.Recast.CertTape.Local

import SIT.SharpCountedCuts
import SIT.SharpBasics

/-! # Every printed line has a separate range of cells including its separator -/
namespace SIT.Sharp.Slots
open FragBuss FragCheck.Pattern Semantics.RingOps
variable {m : World} {p r q a b c : m.R.Word} {i j : m.D}

theorem size_le_of_occurs (h : Occurs m.stream b a) :
    m.O.le (m.h.size b) (m.h.size a) := by
  obtain ⟨l,u,rfl⟩ := h
  change m.O.le _ (m.h.size (l ⋄ b ⋄ u))
  rw [size_cat,size_cat,m.h.add_eq,m.h.add_eq]
  exact m.h.discrete.trans (le_add m.h _ _) (by
    rw [m.h.discrete.add_comm (m.h.size l)]; exact le_add m.h _ _)

theorem line_room (h : m.stream.segment p r a) (le : m.O.le i (m.h.size a)) :
    ¬m.O.le (m.h.size p) (m.O.add (m.h.size r) i) := by
  obtain ⟨_,_,t,rfl⟩ := h
  change ¬m.O.le (m.h.size (((r ⋄ a) ⋄ m.R.word [.sep]) ⋄ t)) _
  rw [size_cat,size_cat,size_cat,size_token,m.h.emb_one,m.h.add_eq,m.h.add_eq,m.h.add_eq]
  exact fun u => m.h.discrete.succ_gt _
    (m.h.discrete.trans (le_add m.h _ _) (m.h.discrete.trans u (add_l m.h _ le)))

theorem line_eq (f : m.stream.segment p r a) (g : m.stream.segment p r b) : a=b := by
  obtain ⟨_,ca,u,h⟩ := f
  obtain ⟨_,cb,v,h'⟩ := g
  have cut := h.symm.trans h'
  simp only [m.stream.assoc] at cut
  have e := m.stream.leftCancel cut
  rw [← m.stream.assoc,←m.stream.assoc b] at e
  rcases m.stream.compare e with ⟨w,hw,_⟩ | ⟨w,hw,_⟩
  · exact (m.stream.single_end cb hw).2.symm
  · exact (m.stream.single_end ca hw).2

theorem start_le (h : m.stream.segment p r a) (g : m.stream.segment p q b)
    (le : m.O.le i (m.h.size a)) (eq : m.O.add (m.h.size r) i = m.O.add (m.h.size q) j) :
    m.O.le (m.h.size q) (m.h.size r) := by
  obtain ⟨v,e⟩ := g.2.2
  rw [m.stream.assoc,m.stream.assoc] at e
  rw [e] at h
  rcases m.stream.segment_split g.1 h with f|⟨t,rt,_⟩
  · exact False.elim (line_room f le (eq.symm ▸ le_add m.h _ _))
  · rw [rt]
    change m.O.le _ (m.h.size (q ⋄ t))
    rw [size_cat,m.h.add_eq]
    exact le_add m.h _ _

theorem line_disjoint (f : m.stream.segment p r a) (g : m.stream.segment p q b)
    (li : m.O.le i (m.h.size a)) (lj : m.O.le j (m.h.size b))
    (eq : m.O.add (m.h.size r) i = m.O.add (m.h.size q) j) :
    r=q ∧ a=b ∧ i=j := by
  have e := m.h.discrete.antisymm (start_le g f lj eq.symm) (start_le f g li eq)
  obtain ⟨u,hu⟩ := f.2.2
  obtain ⟨v,hv⟩ := g.2.2
  rw [m.stream.assoc,m.stream.assoc] at hu hv
  have h := (FragWord.Word.same_cut m.ind (hu.symm.trans hv) ((size_eq ..).mp e)).1
  subst q
  rw [m.h.discrete.add_comm _ i,m.h.discrete.add_comm _ j] at eq
  exact ⟨rfl,line_eq f g,m.h.discrete.add_cancel eq⟩

end SIT.Sharp.Slots

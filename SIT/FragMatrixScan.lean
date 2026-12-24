import SIT.FragScanCuts
import SIT.FragWordName

/-!
# Reading the two side conditions of the induction scheme

All tests are on packed words in an arbitrary model. A tick before a
candidate variable occurrence rules out matching a proper suffix of a
longer name. A bounded-quantifier tag is checked against two literal
copies of one and the same variable word.
-/
namespace SIT.FragMatrixScan
open Semantics.RingOps Words FragScan
open FragTable (Model)
variable {m : Model} {x y p q u v r s : m.R.Word}

def Ends (x : m.R.Word) := ∀ p, x ≠ p ⋄ m.R.word [.tick]
def Closed (x : m.R.Word) :=
  ∀ p r, x = p ⋄ m.R.word [.bd] ⋄ r →
    ∃ u v t, u.isName ∧ v.isName ∧ r = u ⋄ v ⋄ t

def Absent (x : m.R.Word) :=
  ¬∃ p r, Ends p ∧ x = p ⋄ m.R.word (varWord 1) ⋄ r

def Bounded (x : m.R.Word) :=
  (¬∃ p r, x = p ⋄ m.R.word [.all] ⋄ r) ∧
   ¬∃ p u r, u.isName ∧ x = p ⋄ m.R.word [.bd] ⋄ u ⋄ u ⋄ r

theorem token_left {d : Tok} (h : x ⋄ y = m.R.word [d] ⋄ r)
    (hx : x ≠ m.stream.empty) :
    ∃ q, x = m.R.word [d] ⋄ q ∧ r = q ⋄ y :=
  FragWord.Word.compare_le m.ind h.symm
    (m.R.radix_least x.radix (fun he => hx ((Word.eq_empty _).mpr he)))

/-- A single token at a cut is in one of the factors. -/
theorem split_token {d : Tok} (h : x ⋄ y = p ⋄ m.R.word [d] ⋄ r) :
    (∃ q, x = p ⋄ m.R.word [d] ⋄ q ∧ r = q ⋄ y) ∨
    (∃ q, p = x ⋄ q ∧ y = q ⋄ m.R.word [d] ⋄ r) := by
  rcases FragWord.Word.compare m.ind h with h' | ⟨u,hx,hd⟩
  · exact Or.inr h'
  change x = p ⋄ u at hx
  change m.R.word [d] ⋄ r = u ⋄ y at hd
  by_cases hu : u = m.stream.empty
  · rw [hu,rightId] at hx
    rw [hu,leftId] at hd
    exact Or.inr ⟨_,hx.symm.trans (rightId x).symm,hd.symm.trans (leftId _).symm⟩
  obtain ⟨q,rfl,hq⟩ := token_left hd.symm hu
  exact Or.inl ⟨q,hx,hq⟩

theorem token_in_token {d e : Tok} (h : m.R.word [d] = p ⋄ m.R.word [e] ⋄ r) :
    d = e := by
  have hp : p = m.stream.empty := by
    apply Classical.byContradiction
    intro hn
    have he : m.M.le (m.R.emb 16) p.scale :=
      m.R.radix_least p.radix (fun e => hn ((Word.eq_empty _).mpr e))
    have hl : m.M.le (m.R.emb 16) (m.R.word [e] ⋄ r).scale :=
      FragWord.Word.left_le_cat_scale m.ind (m.R.word [e]) r
    have hm := m.R.mul_le_mul he hl
    rw [m.R.mul_emb,← scaleJoin,← h] at hm
    exact absurd ((m.R.le (16*16) 16).mp hm) (by decide)
  rw [hp,leftId] at h
  have e' := (FragWord.Word.same_cut m.ind ((rightId (m.R.word [d])).trans h) rfl).1
  exact (List.cons.inj (m.R.word_inj e')).1

theorem token_in_name (hx : x.isName) {d : Tok}
    (h : x = p ⋄ m.R.word [d] ⋄ r) : d = .tick ∨ d = .v := by
  obtain ⟨t,rfl⟩ := (FragWord.Word.name_iff m.ind x).mp hx
  rcases split_token (x := m.R.ticks t) (y := m.R.word [.v]) h with
    ⟨q,hq,_⟩ | ⟨_,_,hs⟩
  · have eq : m.R.addFn p.raw (m.R.mulFn p.scale (m.R.word [d] ⋄ q).raw) = m.R.emb 0 :=
      congrArg Word.raw hq.symm
    have hz := ((m.R.mul_eq_zero _ _).mp ((m.R.add_eq_zero _ _).mp eq).2).resolve_left p.scale_ne
    have hr : m.R.emb (digit d) = m.R.emb 0 := ((m.R.add_eq_zero _ _).mp hz).1
    exact Or.inl (digit_inj (t := .tick) (m.R.inj hr))
  · exact Or.inr (token_in_token hs).symm

theorem Ends.empty (m : Model) : Ends m.stream.empty :=
  fun _ h => One.ne (a := m.R.word [.tick]) rfl (m.stream.unit h.symm).2

theorem Ends.token {d : Tok} (h : d ≠ .tick) : Ends (m.R.word [d]) := by
  intro p hp
  exact h (token_in_token (r := m.stream.empty) (e := .tick)
    (hp.trans (by rw [rightId])))

theorem Ends.name (hx : x.isName) : Ends x := by
  obtain ⟨t,rfl⟩ := (FragWord.Word.name_iff m.ind x).mp hx
  intro p h
  have hv := (end_unique (p := m.R.ticks t) (a := m.R.word [.v]) h rfl rfl).2
  exact (by decide : Tok.v ≠ .tick) (List.cons.inj (m.R.word_inj hv)).1

theorem Ends.cat (hx : Ends x) (hy : Ends y) : Ends (x ⋄ y) := by
  intro p hp
  by_cases h : y = m.stream.empty
  · rw [h,rightId] at hp
    exact hx p hp
  obtain ⟨q,d,rfl,hd⟩ := last h
  rw [← assoc] at hp
  exact hy q (congrArg (join q) (end_unique hp hd rfl).2)

theorem Ends.right (h : Ends (x ⋄ y)) : Ends y := by
  rintro p rfl
  exact h _ (assoc ..).symm

theorem Ends.raw_zero (h : Ends x) (hz : x.raw = m.R.emb 0) :
    x = m.stream.empty := by
  apply Classical.byContradiction
  intro hn
  obtain ⟨p,d,rfl,hd⟩ := last hn
  have hr := ((m.R.mul_eq_zero _ _).mp ((m.R.add_eq_zero _ _).mp hz).2).resolve_left p.scale_ne
  exact h p (congrArg (join p) (Word.ext (b := m.R.word [.tick]) hd hr))

theorem Closed.name (hx : x.isName) : Closed x := by
  intro p r h
  exact False.elim (by have := token_in_name hx h; cases this <;> contradiction)

theorem Closed.token {d : Tok} (h : d ≠ .bd) : Closed (m.R.word [d]) := by
  intro p r hp
  exact False.elim (h (token_in_token hp))

theorem Closed.cat (hx : Closed x) (hy : Closed y) : Closed (x ⋄ y) := by
  intro p r h
  rcases split_token h with ⟨q,hq,rfl⟩ | ⟨q,_,hq⟩
  · obtain ⟨u,v,t,hu,hv,rfl⟩ := hx _ _ hq
    exact ⟨u,v,t ⋄ y,hu,hv,by rw [assoc,assoc]⟩
  · exact hy _ _ hq

theorem split_head {d e : Tok} (h : m.R.word [d] ⋄ y = p ⋄ m.R.word [e] ⋄ r) :
    (d = e ∧ y = r) ∨ ∃ q, y = q ⋄ m.R.word [e] ⋄ r := by
  by_cases hp : p = m.stream.empty
  · rw [hp,leftId] at h
    obtain ⟨he,hr⟩ := FragWord.Word.same_cut m.ind h rfl
    exact Or.inl ⟨(List.cons.inj (m.R.word_inj he)).1,hr⟩
  obtain ⟨q,_,he⟩ := token_left h.symm hp
  exact Or.inr ⟨q,he⟩

theorem Closed.bd (hu : u.isName) (hv : v.isName) (hx : Closed x) :
    Closed (m.R.word [.bd] ⋄ u ⋄ v ⋄ x) := by
  intro p r h
  rcases split_head h with ⟨_,rfl⟩ | ⟨q,hq⟩
  · exact ⟨u,v,x,hu,hv,rfl⟩
  · exact ((Closed.name hu).cat ((Closed.name hv).cat hx)) _ _ hq

theorem v1_split (m : Model) :
    m.R.word (varWord 1) = m.R.word [.tick] ⋄ m.R.word [.v] :=
  FragWord.word_append m.R m.ind [.tick] [.v]

theorem Absent.token {d : Tok} (h : d ≠ .tick) : Absent (m.R.word [d]) := by
  rintro ⟨p,r,_,hp⟩
  rw [v1_split,assoc] at hp
  exact h (token_in_token hp)

theorem Absent.name_iff (hx : x.isName) :
    Absent x ↔ x ≠ m.R.word (varWord 1) := by
  constructor
  · rintro h rfl
    exact h ⟨_,m.stream.empty, Ends.empty m, by rw [leftId,rightId]⟩
  · rintro h ⟨p,r,hp,he⟩
    obtain ⟨t,ht⟩ := (FragWord.Word.name_iff m.ind _).mp hx
    have hl : m.M.le p.scale (m.R.ticks t).scale := by
      apply (m.R.mul_le _ _ _ (m.R.word [.v]).scale_ne).mp
      have hv := (FragWord.Word.var_name m.ind m.R 1).scale_bound
      have hk : m.M.le (m.R.word [.v]).scale (m.R.word (varWord 1) ⋄ r).scale :=
        m.R.trans hv (FragWord.Word.left_le_cat_scale m.ind _ _)
      have hj := m.R.mul_le_mul_left p.scale hk
      have hs : m.R.mulFn p.scale (m.R.word (varWord 1) ⋄ r).scale =
          m.R.mulFn (m.R.ticks t).scale (m.R.word [.v]).scale :=
        congrArg Word.scale (he.symm.trans ht)
      exact hs ▸ hj
    obtain ⟨v,hv,_⟩ := FragWord.Word.compare_le m.ind (a := p) (c := m.R.ticks t)
      (d := m.R.word [.v]) (he.symm.trans ht) hl
    have hz : m.R.addFn p.raw (m.R.mulFn p.scale v.raw) = m.R.emb 0 :=
      congrArg Word.raw hv.symm
    rw [hp.raw_zero ((m.R.add_eq_zero _ _).mp hz).1,leftId] at he
    exact h (FragWord.Word.name_prefix m.ind hx (FragWord.Word.var_name m.ind m.R 1)
      ((rightId x).trans he)).1

theorem Absent.cat_iff (hx : Ends x) : Absent (x ⋄ y) ↔ Absent x ∧ Absent y := by
  constructor
  · intro h
    constructor
    · rintro ⟨p,r,hp,rfl⟩
      exact h ⟨p,r ⋄ y,hp,by rw [assoc,assoc]⟩
    · rintro ⟨p,r,hp,rfl⟩
      exact h ⟨x ⋄ p,r,hx.cat hp,by rw [assoc]⟩
  · rintro ⟨ha,hb⟩ ⟨p,r,hp,he⟩
    rw [v1_split,assoc] at he
    rcases split_token he with ⟨q,hq,eq⟩ | ⟨q,rfl,hq⟩
    · have ne : q ≠ m.stream.empty := by
        intro e
        rw [e,rightId] at hq
        exact hx p hq
      obtain ⟨s,rfl,_⟩ := token_left eq.symm ne
      exact ha ⟨p,s,hp,by rw [v1_split,assoc]; exact hq⟩
    · exact hb ⟨q,r,hp.right,by rw [v1_split,assoc]; exact hq⟩

theorem Bounded.token {d : Tok} (ha : d ≠ .all) (hb : d ≠ .bd) :
    Bounded (m.R.word [d]) := by
  constructor
  · rintro ⟨_,_,h⟩
    exact ha (token_in_token h)
  · rintro ⟨_,_,_,_,h⟩
    exact hb (token_in_token h)

theorem Bounded.name (hx : x.isName) : Bounded x := by
  constructor
  · rintro ⟨_,_,h⟩
    cases token_in_name hx h <;> contradiction
  · rintro ⟨_,_,_,_,h⟩
    cases token_in_name hx h <;> contradiction

theorem Bounded.left (h : Bounded (x ⋄ y)) : Bounded x := by
  constructor
  · rintro ⟨p,r,rfl⟩
    exact h.1 ⟨p,r ⋄ y,by simp only [assoc]⟩
  · rintro ⟨p,u,r,hu,rfl⟩
    exact h.2 ⟨p,u,r ⋄ y,hu,by simp only [assoc]⟩

theorem Bounded.right (h : Bounded (x ⋄ y)) : Bounded y := by
  constructor
  · rintro ⟨p,r,rfl⟩
    exact h.1 ⟨x ⋄ p,r,by rw [assoc]⟩
  · rintro ⟨p,u,r,hu,rfl⟩
    exact h.2 ⟨x ⋄ p,u,r,hu,by rw [assoc]⟩

private theorem repeated {v w : m.R.Word} (hu : u.isName) (hv : v.isName)
    (hw : w.isName) (e : u ⋄ u ⋄ x = v ⋄ w ⋄ y) : v = w := by
  obtain ⟨rfl,h⟩ := FragWord.Word.name_prefix m.ind hu hv e
  exact (FragWord.Word.name_prefix m.ind hu hw h).1

theorem Bounded.cat_iff (hx : Closed x) : Bounded (x ⋄ y) ↔ Bounded x ∧ Bounded y := by
  refine ⟨fun h => ⟨h.left,h.right⟩,?_⟩
  rintro ⟨ha,hb⟩
  constructor
  · rintro ⟨p,r,he⟩
    rcases split_token he with ⟨q,hq,_⟩ | ⟨q,_,hq⟩
    · exact ha.1 ⟨p,q,hq⟩
    · exact hb.1 ⟨q,r,hq⟩
  · rintro ⟨p,u,r,hu,he⟩
    rcases split_token he with ⟨q,hq,eq⟩ | ⟨q,_,hq⟩
    · obtain ⟨v,w,t,hv,hw,rfl⟩ := hx _ _ hq
      rw [assoc,assoc] at eq
      obtain rfl := repeated hu hv hw eq
      exact ha.2 ⟨p,v,t,hv,hq⟩
    · exact hb.2 ⟨q,u,r,hu,hq⟩

theorem Bounded.all (x : m.R.Word) : ¬Bounded (m.R.word [.all] ⋄ x) :=
  fun h => h.1 ⟨_,x,(leftId _).symm⟩

theorem Bounded.bd_iff (hu : u.isName) (hv : v.isName) :
    Bounded (m.R.word [.bd] ⋄ u ⋄ v ⋄ x) ↔ u ≠ v ∧ Bounded x := by
  constructor
  · intro h
    refine ⟨?_,h.right.right.right⟩
    rintro rfl
    exact h.2 ⟨_,u,x,hu,(leftId _).symm⟩
  · rintro ⟨hn,hx⟩
    have hy : Bounded (u ⋄ v ⋄ x) :=
      (Bounded.cat_iff (Closed.name hu)).mpr ⟨Bounded.name hu,
        (Bounded.cat_iff (Closed.name hv)).mpr ⟨Bounded.name hv,hx⟩⟩
    constructor
    · rintro ⟨_,r,he⟩
      rcases split_head he with ⟨h,_⟩ | ⟨q,hq⟩
      · contradiction
      · exact hy.1 ⟨q,r,hq⟩
    · rintro ⟨_,w,r,hw,he⟩
      rcases split_head he with ⟨_,h⟩ | ⟨q,hq⟩
      · exact hn (repeated hw hu hv h.symm)
      · exact hy.2 ⟨q,w,r,hw,hq⟩

end SIT.FragMatrixScan

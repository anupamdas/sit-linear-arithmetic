import Rank.BalanceTest

/-!
# The sharp formula-root test on every interval of a line
-/

namespace Rank.Print

open SIT SIT.FragBuss SIT.FragDef SIT.Semantics SIT.Words Blocks.Parser Blocks.Plain Rank.Engine
open scoped SIT.Sharp
noncomputable section
variable {m : Engine} {h : m.Upper} {w v x y z a b p : Text h} {i j k d n : m.X} {s u t : m.Pos} {r : m.Page} {c : Channel}


open Sharp.Grammar

theorem form_tag (d : Tok) : d ∈ formTags ↔ 2 ≤ digit d ∧ digit d ≤ 12 := by
  cases d <;> decide

theorem le_num (h : m.Upper) (a b : ℕ) : (a:m.X) ≤ (b:m.X) ↔ a ≤ b := by
  rw [← emb h,← emb h]
  exact (W h).R.le a b

theorem Block.head_tags (g : Block w r) (s : m.Pos) :
    s.head r.p ↔ ∃ d ∈ formTags, m.lang.token w.code s.start d := by
  have l : (12 : m.X) ≤ m.R.len r.p := by counting [g.setup.big]
  read_terms [Span.head,up l]
  rw [g.eq]
  constructor
  · rintro ⟨v,a,b,t⟩
    have q : v ≤ (13:m.X) := by counting
    obtain ⟨d,e⟩ := (token_exists h w.code s.start).mp ⟨v,q,t⟩
    have f := e
    rw [token] at f
    rw [nibble_unique t f] at a b
    exact ⟨d,(form_tag d).mpr ⟨(le_num h 2 _).mp b,(le_num h _ 12).mp a⟩,e⟩
  · rintro ⟨d,a,b⟩
    rw [token] at b
    obtain ⟨f,t⟩ := (form_tag d).mp a
    exact ⟨_,(le_num h _ 12).mpr t,(le_num h 2 _).mpr f,b⟩

theorem Block.head (g : Block w r) (a : At w s x) (l : s.start < s.stop) :
    s.head r.p ↔ Head x := by
  rw [g.head_tags]
  exact exists_congr fun d => and_congr_right fun _ => a.first l d

theorem At.proper (a : At w s x) (l : s.start ≤ i) (b : i < s.stop) :
    ∃ p, At w ⟨s.start,i⟩ p ∧ Sharp.Pref p x ∧ p ≠ x := by
  obtain ⟨p,q,d,f,_⟩ := a.cut l b.le
  refine ⟨p,f,⟨q,d⟩,?_⟩
  rintro rfl
  have z : s.start+size p = i := f.end_eq
  exact b (a.end_eq.ge.trans z.le)

theorem At.prefix (a : At w s x) (b : Sharp.Pref p x) (ne : p ≠ x) :
    ∃ i, s.start ≤ i ∧ i < s.stop ∧ At w ⟨s.start,i⟩ p := by
  obtain ⟨q,rfl⟩ := b
  obtain ⟨i,d,g,f,v⟩ := a.split
  refine ⟨i,d,lt_of_le_of_ne g ?_,f⟩
  intro e
  have z := v.empty_iff.mp e
  subst q
  exact ne (Sharp.rightId _).symm

theorem top_bound (g : Block w r) : r.top ≤ m.R.len r.p := by
  rw [g.eq]; exact g.high.trans (width_le _)

theorem Block.form_iff (g : Block w r) (a : At w s x) (b : In s r)
    (clean : NoSep x) : r.form s ↔ Root x := by
  read_terms [Language.allOf,Language.oneOf,Language.every,Language.any,List.foldr_cons,List.foldr_nil,id_eq,Region.form,windowL,Span.nonempty]
  rw [g.score a b]
  constructor
  · rintro ⟨l,z,score,f⟩
    refine ⟨(Sharp.Weight.tree_iff ..).mpr ⟨clean,score,?_⟩,(g.head a l).mp z⟩
    intro p u ne
    obtain ⟨i,d,e,k⟩ := a.prefix u ne
    exact (g.before k ⟨b.1,e.le.trans b.2⟩).mp
      (f i (e.le.trans (b.2.trans (top_bound g))) e d)
  · rintro ⟨tr,d⟩
    have l : s.start < s.stop := a.nonempty_iff.mpr tr.ne
    refine ⟨l,(g.head a l).mpr d,tr.sum,?_⟩
    intro i _ e t
    obtain ⟨p,u,k,ne⟩ := a.proper t e
    exact (g.before u ⟨b.1,e.le.trans b.2⟩).mpr (tr.before_le k ne)

theorem Block.subform (g : Block w r) (a : At w s x) (b : In s r)
    (u : Formed x) (d : Within t s) (q : At w t y) : r.form t ↔ Formed y := by
  have p := u.2.inside (a.part_of q d)
  have clean : NoSep y := by
    obtain ⟨_,_,e⟩ := a.part_of q d
    have f := u.1.1.clean
    rw [e] at f
    exact (Sharp.Weight.clean_parts (Sharp.Weight.clean_parts f).2).1
  rw [g.form_iff q (d.trans b) clean]
  exact ⟨fun h => ⟨h,p⟩,And.left⟩


end
end Rank.Print


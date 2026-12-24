import Rank.Premises

/-!
# The two implications for a justified, printed Hilbert line
-/

namespace Rank.Print

open SIT SIT.FragBuss SIT.FragDef SIT.Semantics SIT.Words Blocks.Parser Blocks.Plain Rank.Engine
open scoped SIT.Sharp
noncomputable section
variable {m : Engine} {h : m.Upper} {w v x y z a b p : Text h} {i j k d n : m.X} {s u t : m.Pos} {r : m.Page} {c : Channel} {U : Theory} {d : Tok} {R : Rating h U}


def Rating.labels (R : Rating h U) : Lines.Labels (Text h) :=
  ⟨Formed,R.axiomTest,(·.isName),tag h .imp,tag h .all⟩

def Good (R : Rating h U) (w : Text h) :=
  (W h).stream.good ((W h).stream.ok R.labels) w

theorem Good.form (f : Good R w) (b : (W h).stream.member w x) : Formed x :=
  let ⟨_,d⟩ := b
  (f.2 _ _ d).1

theorem Access.member (t : Access r w i x) (q : At w ⟨0,i⟩ p) :
    (W h).stream.member p x :=
  let ⟨_,d,a,_,l,_⟩ := t
  d.member a q l

theorem Good.access (f : Good R w) (e : r.b = 0) (q : At w ⟨0,i⟩ p)
    (d : (W h).stream.member p x) : Access r w i x := by
  obtain ⟨s,b,a,l⟩ := q.member d
  have t := f.form (b.member a (At.whole w) b.hi)
  exact ⟨s,b,a,a.nonempty_iff.mpr t.1.1.ne,l,.inl (by rw [e]; exact nn _)⟩

theorem checked (r : m.Page) (U : Theory) (s : m.Pos) :
    r.checked U s ↔ r.parsed U s ∧ r.blank U s.stop ∧
      (r.isAxiom U s ∨ r.gen s ∨ r.mp s) := by read_terms [Language.allOf,Language.oneOf,Language.every,Language.any,List.foldr_cons,List.foldr_nil,id_eq,Region.checked]

theorem RangeLine.accepted (d : RangeLine w s) (g : Block w r)
    (R : Rating h U) (a : At w s x) (b : In s r) (q : At w ⟨0,s.start⟩ p)
    (t : r.checked U s) : (W h).stream.ok R.labels p x := by
  obtain ⟨parse,_,just⟩ := (checked ..).mp t
  have y := g.read R a b (d.nosep a) parse
  have l : s.start < s.stop := a.nonempty_iff.mpr y.form.1.1.ne
  rw [y.axiomTest,a.gen g l,a.mp g] at just
  refine ⟨y.form,?_⟩
  rcases just with j|⟨u,v,h,e,t⟩|⟨u,k,z⟩
  · exact .inl j
  · exact .inr (.inr ⟨u,v,h,e.member q,t⟩)
  · exact .inr (.inl ⟨u,k.member q,z.member q⟩)

theorem Bar.noHead (d : Bar w i) (l : i < size w) (g : Block w r) (j : m.X) :
    ¬ (Span.mk (L := m.lang) i j).head r.p := by
  rw [g.head_tags]
  rintro ⟨t,b,y⟩
  have e := ((At.one w l t).mp y).unique ((At.one w l .sep).mp d)
  have eq : t = .sep := (List.cons.inj ((W h).R.word_inj e)).1
  subst t
  exact (by decide : Tok.sep ∉ Sharp.Grammar.formTags) b

theorem Good.check (f : Good R w) (g : Block w r) (e : r.b = 0) (P : Ideal R w)
    (v : ∀ e k, k ≤ U.level → r.state e k = P.tape e k)
    (d : RangeLine w s) (b : In s r) : s.start < s.stop ∧ r.checked U s := by
  obtain ⟨x,a⟩ := at_exists w d.le d.hi.le
  obtain ⟨p,q⟩ := at_exists w (nn s.start) (d.le.trans d.hi.le)
  have y := f.2 _ _ (d.segment a q (At.whole w) d.hi)
  have t : Formed x := y.1
  have l : s.start < s.stop := a.nonempty_iff.mpr t.1.1.ne
  have z := P.valid g a b t v
  have u := g.read R a b (d.nosep a) z
  rw [checked,u.axiomTest,a.gen g l,a.mp g]
  refine ⟨l,z,(P.off_head g d.hi (d.ends.noHead d.hi g 0)).mp (P.agrees_all v _),?_⟩
  rcases y.2 with j|⟨u,k,z⟩|⟨u,z,n,a,i⟩
  · exact .inl j
  · exact .inr (.inr ⟨u,f.access e q k,f.access e q z⟩)
  · exact .inr (.inl ⟨u,z,n,f.access e q a,i⟩)


end
end Rank.Print


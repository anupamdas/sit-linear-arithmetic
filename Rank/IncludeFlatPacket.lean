import Rank.IncludeFlatLines

/-!
A whole-word proof supplies one complete region. Attach the single
mark and reuse the ambient bound on the auxiliary tape assignment.
-/
namespace Rank.Engine.FlatInclusion

open SIT SIT.FragBuss SIT.FragDef SIT.Semantics SIT.Words Blocks.Parser Blocks.Plain Rank.Engine
open scoped SIT.Sharp
noncomputable section
variable {m : Engine} {r : m.Page} {I J : m.Source} {c : Channel}
  {i j k n p q t u v w x y z : m.X} {σ : ℕ → m.X} {U : Theory} {s : m.Pos}



theorem extract (g : I.flat U) :
    ∃ r : m.Page, r.toInput = I ∧ r.b = 0 ∧ Bundle I U r.top ∧
      I.finalLine r.top ∧ Setup r ∧ (∀ c, r.counters c) ∧ r.lines U := by
  rw [Input.flat,someL] at g
  obtain ⟨n,l,v⟩ := g
  rw [all_cons,all_cons,all_cons,all_cons,all_cons,all_cons,all_nil,
    num_iff,lle,num,Nat.cast_ofNat,limits,before l] at v
  obtain ⟨a,b,c,d,h,u,_⟩ := v
  have y : 13 ≤ m.R.len I.p := by counting
  simp only [num,Nat.cast_ofNat,up y] at h
  obtain ⟨j,_,k,w,t,e,g⟩ := u
  let r : m.Page := ⟨I,0,n,j,k,t⟩
  have p : r.top=n := zero_add _
  have f : Bundle I U n := ⟨a,b,c,h⟩
  change r.ok U at g
  rw [Region.ok,all_cons,all_cons,all_cons,all_nil,and_true,Print.channels_iff] at g
  have z : 4*(0+n)+1 ≤ m.R.len I.p := by rw [zero_add,a]
  exact ⟨r,rfl,rfl,p.symm ▸ f,by rw [p]; exact d,(shape_iff l w e z).mp g.1,g.2⟩

theorem final_span (h : n ≤ m.R.len I.p) (v : I.finalLine n) :
    ∃ s : m.Pos, s.stop+1=n ∧ I.line s ∧ s.spells I.p I.a := by
  rw [Input.finalLine,inside h] at v
  obtain ⟨i,l,e⟩ := v
  rw [bothL,leq,lsucc,inside (l.le.trans h)] at e
  obtain ⟨x,j,_,g⟩ := e
  exact ⟨⟨j,i⟩,x,(bothL ..).mp g⟩

theorem packet (v : I.flat U) : ∃ t n, Packet (paint I t) U n := by
  obtain ⟨r,rfl,h,b,u,e,d,g⟩ := extract v
  obtain ⟨s,w,f,y⟩ := final_span b.low u
  have l : s.stop < r.top := (lt_add_one _).trans_eq w
  obtain ⟨t,z,a⟩ := singleton (b.small.mono l.le)
  rw [w] at z a
  let J := paint r.toInput t
  have bit (i : m.X) (v : i < r.top) : J.marks i ↔ i=s.stop := a i v
  have p := pane b e t
  refine ⟨t,r.top,⟨preserve b z,⟨s,w,f,(bit _ l).mpr rfl,y⟩,?_⟩⟩
  intro i lt mark
  have x := (bit _ lt).mp mark
  subst i
  have endAt : EndAt J s.stop (fresh r t) :=
    ⟨rfl,p.move.setup,(bare f).2.2.1,.inl (fresh_start h t),
      fun j _ y m => y.ne ((bit _ (y.trans l)).mp m),
      (fresh_top ..).trans w.symm,p.move.counters d⟩
  exact endAt.send (lines p h g)

theorem normal (U : Theory) (m : Engine) (σ : Val m.X) (t : m.X) :
    Normal (paint (Flat.values U m.R σ) t) U := by
  intro i h
  have c : 0 < U.count := by simp [Theory.count]
  simp only [paint,Flat.values,if_neg (Nat.ne_of_gt (c.trans_le h)),
    if_neg (show ¬(0 < i ∧ i < U.count) from fun f => Nat.not_lt_of_ge h f.2)]
  rfl

theorem functional (U : Theory) (p a : m.X)
    (g : m.R.sat (Blocks.pair p a) (Flat.functional U)) :
    m.R.sat (Blocks.pair p a) (Blocks.Parser.functional U) := by
  obtain ⟨σ,l,v⟩ := (Flat.functional_iff ..).mp g
  obtain ⟨t,n,k⟩ := packet (I := Flat.values U m.R σ) v
  have r : m.R.sat (Blocks.pair (σ 0) (σ 1)) (Blocks.Parser.functional U) :=
    k.witness (normal U m σ t)
  rw [l.1 0 (by omega),l.1 1 (by omega)] at r
  exact r

end
end Rank.Engine.FlatInclusion

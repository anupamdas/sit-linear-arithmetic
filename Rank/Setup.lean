import Rank.Region

/-!
# Checking the size fields and choosing them without large numbers
-/

namespace Rank.Engine

open SIT SIT.FragBuss SIT.FragDef SIT.Semantics Blocks.Parser
noncomputable section
variable {m : Engine} {n b h g p h' g' p' : m.X} {r : m.Page}


/-- Keep quantified lists of conditions intact. Unfold only the small
displayed collections of conjuncts or disjuncts. -/
theorem all_of (L : Language) (p : L.B) (ps : List L.B) :
    L.allOf (p::ps) = L.both p (L.allOf ps) := rfl
theorem one_of (L : Language) (p : L.B) (ps : List L.B) :
    L.oneOf (p::ps) = L.either p (L.oneOf ps) := rfl
theorem no_all (L : Language) : L.allOf [] = L.tt := rfl
theorem no_one (L : Language) : L.oneOf [] = L.ff := rfl

theorem shape_iff (mr : r.m ≤ m.R.len r.p) (gr : r.group ≤ m.R.len r.p)
    (pr : r.page ≤ m.R.len r.p) (e : 4*(r.b+r.m)+1 ≤ m.R.len r.p) :
    r.shape ↔ Setup r := by
  read_terms [Region.shape,Language.allOf,Language.every,List.foldr_cons,List.foldr_nil,id_eq,up mr]
  constructor
  · rintro ⟨a,k,g,v,_,f,l⟩
    have h : PieceSize r.ell r.h := k
    have b := (roof_iff gr h.pos).mp g
    have t := b.2.1
    rw [width] at t
    have q : 0 < r.group := by counting [nn r.ell]
    exact ⟨a,e,h,b,v,f,(roof_iff pr q).mp l⟩
  · intro s
    obtain ⟨v,q,d⟩ := s.pages
    obtain ⟨w,h,l⟩ := scale_exists s.size
    have l' : v ≤ r.m := (edge_unique q h).symm ▸ le_self_add.trans l
    exact ⟨s.size,s.key,(roof_iff gr s.hp).mpr s.groups,v,l',q,(roof_iff pr s.gp).mpr d⟩

theorem Setup.shape (s : Setup r) : r.shape :=
  (shape_iff s.mroom s.groom s.proom s.room).mpr s

theorem setup_exists (x : m.Source) (a : 3 ≤ n) (e : 4*(b+n)+1 ≤ m.R.len x.p) :
    ∃ h g p, Setup (m := m) ⟨x,b,n,h,g,p⟩ := by
  obtain ⟨h,d⟩ := size_exists (m.R.len n)
  obtain ⟨g,k⟩ := roof_exists ((length_small n).add (nat_small m 3)) d.pos
  simp only [Nat.cast_ofNat] at k
  obtain ⟨v,u,l⟩ := scale_exists a
  have f : Small (v+1) :=
    (length_small x.p).mono (l.trans (by counting [nn b]))
  obtain ⟨p,t⟩ := roof_exists f (show 0 < g by have := k.2.1; counting [nn (m.R.len n)])
  refine ⟨h,g,p,a,e,d,?_,v,u,t⟩
  rw [width]
  exact k

theorem setup_unique (x : m.Source)
    (s : Setup (m := m) ⟨x,b,n,h,g,p⟩) (z : Setup (m := m) ⟨x,b,n,h',g',p'⟩) :
    h = h' ∧ g = g' ∧ p = p' := by
  have hk : h = h' := PieceSize.unique s.key z.key
  subst h'
  have gk : g = g' := s.groups.unique (by
    have q := z.groups
    rw [width] at q ⊢
    exact q)
  subst g'
  obtain ⟨v,l,d⟩ := s.pages
  obtain ⟨u,k,t⟩ := z.pages
  have eq := edge_unique l k
  subst u
  exact ⟨rfl,rfl,d.unique t⟩

theorem Setup.tape_width (s : Setup r) : r.localWidth ≤ m.R.len r.p := by
  rw [localWidth]
  have f := lle_self (3*r.h+1)
  counting [s.hm,s.room,s.size,nn r.b]

theorem Setup.width_bound (s : Setup r) : r.width ≤ m.R.len r.p := s.wg.trans s.groom


end
end Rank.Engine


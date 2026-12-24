import SIT.SharpQueue

/-! Local proof of correctness of the sorted tape generator. -/
namespace SIT.Sharp.Queue
open FragBuss FragDef Semantics
variable {D : Type} {R : Ops D}
variable {z sep n s t i a j b k p q d : D} {W K : Test D} {L : Letters D}
variable (H : R.Models 0) (src : Source R z sep n K L)
  (tape : Printed R z sep (R.succ n) K L W)

include H
theorem Progress.start (z sep : D) (K : Test D) (L : Letters D) (W : Test D) :
    Progress R z sep K L W R.zero := by
  intro i _ a _ _
  exact ⟨_,H.discrete.least _,_,H.discrete.least _,
    ⟨⟨H.discrete.refl _,Or.inl rfl,fun q _ _ l => (l (H.discrete.least _)).elim⟩,
    H.discrete.add_zero _⟩,H.discrete.least _,fun j _ l => (l (H.discrete.least _)).elim⟩

theorem Progress.at_visit (prog : Progress R z sep K L W s)
    (h : First R z sep K L W s i a) (hi : R.le i (R.len z)) (ha : R.le a (R.len z))
    (c : Cursor R z sep W s p k) : R.le k a ∧ Copy R z L W i p k := by
  obtain ⟨u,_,v,_,cv,rest⟩ := prog i hi a ha h
  have eu := cv.1.unique H c.1
  have ev := cv.unique H c
  rwa [eu,ev] at rest

include src tape

theorem Progress.write_cell (hs : ¬R.le (R.succ n) s)
    (h : First R z sep K L W s i a) (c : Cursor R z sep W s p k)
    (hz : R.le p (R.len z)) (hk : R.le k a) :
    (k=a ∧ W s sep) ∨
    (¬R.le a k ∧ ¬W s sep ∧ ∃ d, R.le d (R.len z) ∧ L i k d ∧ W s d) := by
  have ⟨iz,az⟩ := src.small h.1.1
  have v : Visit R z sep K L W s i a k := ⟨h,p,hz,c⟩
  by_cases e : k=a
  · exact Or.inl ⟨e,tape.issued hs
      ⟨i,iz,a,az,k,H.discrete.trans hk az,v,Or.inl ⟨e,rfl⟩⟩⟩
  have lt : ¬R.le a k := fun ge => e (H.discrete.antisymm hk ge)
  obtain ⟨d,bd,l,ne⟩ := src.token h.1.1 lt
  have written := tape.issued hs
    ⟨i,iz,a,az,k,H.discrete.trans hk az,v,Or.inr ⟨lt,l⟩⟩
  exact Or.inr ⟨lt,fun w => ne (tape.unique hs written w),_,bd,l,written⟩

theorem Progress.step (small : R.le (R.succ n) (R.len z))
    (hs : ¬R.le (R.succ n) s) (prog : Progress R z sep K L W s) :
    Progress R z sep K L W (R.succ s) := by
  have lim := H.discrete.trans (H.discrete.discrete hs) small
  have l := le_add H s R.one
  intro i iz a az e
  by_cases endp : W s sep
  · exact ⟨_,lim,_,H.discrete.least _,
      ⟨⟨H.discrete.refl _,Or.inr ⟨s,H.discrete.trans l lim,rfl,endp⟩,
        fun _ _ ge lt => (lt ge).elim⟩,H.discrete.add_zero _⟩,H.discrete.least _,
      fun j _ lt => (lt (H.discrete.least _)).elim⟩
  have gap (q) (_ : R.le q (R.len z)) (h : R.le s q) (u : ¬R.le (R.succ s) q) :
      ¬W q sep := by
    rw [H.discrete.antisymm (le_not_succ H u) h]
    exact endp
  have f := (First.stable H l gap).mp e
  obtain ⟨p,pz,k,_,c,le,cp⟩ := prog i iz a az f
  obtain ⟨lt,_,d,dz,hL,hw⟩ := (Progress.write_cell H src tape hs f c pz le).resolve_left
    (fun u => endp u.2)
  have ka := H.discrete.discrete lt
  refine ⟨p,pz,_,H.discrete.trans ka az,⟨⟨H.discrete.trans c.1.1 l,c.1.2.1,?_⟩,?_⟩,ka,?_⟩
  · intro q qz pq qs
    by_cases g : R.le s q
    · exact gap q qz g qs
    · exact c.1.2.2 _ qz pq g
  · rw [Functional.Ops.succ,← H.discrete.add_assoc,c.2]; rfl
  · intro j jz jk
    by_cases g : R.le k j
    · have eq := H.discrete.antisymm (le_not_succ H jk) g
      rw [eq,c.2]
      exact ⟨_,dz,hL,hw⟩
    · exact cp _ jz g

theorem Progress.close (hs : ¬R.le (R.succ n) s) (prog : Progress R z sep K L W s)
    (h : First R z sep K L W s i a) (endp : W s sep) :
    ∃ p, R.le p (R.len z) ∧ Record R z sep L W i a p s := by
  have ⟨iz,az⟩ := src.small h.1.1
  obtain ⟨p,pz,k,_,c,le,cp⟩ := prog i iz a az h
  obtain ⟨e,_⟩ := (Progress.write_cell H src tape hs h c pz le).resolve_right (fun u => u.2.1 endp)
  subst k
  exact ⟨p,pz,c.1,endp,c.2,cp⟩

theorem Progress.valid (hs : ¬R.le (R.succ n) s) (prog : Progress R z sep K L W s)
    (endp : W s sep) :
    ∃ i a p, First R z sep K L W s i a ∧ R.le p (R.len z) ∧ Record R z sep L W i a p s := by
  obtain ⟨i,_,a,_,_,_,h,_⟩ := tape.delimiter hs endp
  obtain ⟨p,pz,r⟩ := prog.close H src tape hs h.1 endp
  exact ⟨_,_,p,h.1,pz,r⟩

theorem Record.first (hs : ¬R.le (R.succ n) s) (prog : Progress R z sep K L W s)
    (h : K i a) (r : Record R z sep L W i a p s) :
    First R z sep K L W s i a := by
  obtain ⟨j,b,q,f,_,v⟩ := prog.valid H src tape hs r.2.1
  have pq := r.1.unique H v.1
  subst q
  have ab := Cursor.unique H (show Cursor R z sep W s p a from ⟨r.1,r.2.2.1⟩)
    ⟨v.1,v.2.2.1⟩
  subst b
  suffices i=j by rwa [this]
  apply src.literal h f.1.1
  intro k lt
  have kz := H.discrete.trans ((H.discrete.total _ _).resolve_right lt) (src.small h).2
  obtain ⟨d,_,x,w⟩ := r.2.2.2 _ kz lt
  obtain ⟨e,_,y,u⟩ := v.2.2.2 _ kz lt
  have up : ¬R.le (R.succ n) (R.add p k) := by
    intro bad
    apply hs
    rw [← r.2.2.1]
    exact H.discrete.trans bad (add_l H _ ((H.discrete.total _ _).resolve_right lt))
  exact ⟨d,x,(tape.unique up w u).symm ▸ y⟩

end SIT.Sharp.Queue

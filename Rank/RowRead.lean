import Rank.Table

/-!
# Soundness of the supplied row check, including padded pieces
-/

namespace Rank.Engine

open SIT SIT.FragBuss SIT.FragDef SIT.Semantics Blocks.Parser
noncomputable section
variable {m : Engine} {r : m.Page} {c : Channel} {i j k x y z d u v : m.X}

open Blocks.Plain

variable {L : Book r c}

theorem Setup.dictionary_iff (s : Setup r) (L : Book r c) (t : r.tableOK c)
    (q : 1 < r.h) (a : r.piece i) (g : r.key i k) (l : j ≤ r.h) :
    r.dictionary c k j x ↔ Rev L i j x := by
  have hi := (s.piece_iff.mp a).1
  obtain ⟨w,_,h,_,d,b⟩ := s.row.mp ((s.tableOK.mp t).1 q i hi a)
  have e := s.key_unique q h g
  subst w
  let F (n : m.X) := ∃ z, z ≤ r.h ∧ Rev L i n z ∧ r.dictionary c k n z
  have f : m.Scan F := by
    unfold F
    apply s.small_h.ex
    apply Scan.and
    · apply Rev.scan s L <;> scanning
    unfold Region.dictionary
    apply Local.read
    · scanning
    · scanning
    · simp only [address,cantor_eq,tri]
      scanning
    · scanning
    · scanning
  suffices F j by
    obtain ⟨v,_,p,u⟩ := this
    exact ⟨fun y => ((s.dictionary.mp u).unique (s.dictionary.mp y)) ▸ p,
      fun y => by rw [← p.unique y]; exact u⟩
  refine f.step_induction (s.small_h.mono l) ⟨0,nn _,.init _ hi.le,d⟩ ?_
  rintro n hl ⟨z,_,p,u⟩
  have lt := hl.trans_le l
  obtain ⟨w,_,v,_,y,_,r',d',end',inc⟩ := (s.rowStep lt).mp (b _ lt)
  have vz := (s.dictionary.mp d').unique (s.dictionary.mp u)
  subst v
  obtain ⟨v,vh⟩ := Rev.total L hi.le (n+1)
  have eq := inc_unique (Rev.succ s r' p vh) inc
  exact ⟨v,vh.bound.2,vh,by rw [eq]; exact end'⟩

theorem Setup.partial (s : Setup r) :
    r.partialCount c i z x ↔ (r.h = 1 ∧ z = 1 ∧
      ∃ d, d ≤ 13 ∧ m.lang.nibble r.p (r.b+i) d ∧ m.lang.increment c d 0 x) ∨
    (1 < r.h ∧ ∃ k, k ≤ r.m ∧ ∃ u, u ≤ r.h ∧ ∃ j, j ≤ r.h ∧ ∃ y, y ≤ r.h ∧
      r.key i k ∧ r.fill i u ∧ z+j = u ∧
      r.dictionary c k j y ∧ r.dictionary c k u (x+y)) := by
  read_terms [Language.allOf,Language.oneOf,Language.every,Language.any,List.foldr_cons,List.foldr_nil,id_eq,Region.partialCount,up s.big,up s.mroom,up s.hroom]

theorem Setup.partial_iff (s : Setup r) (cl : Clean r) (L : Book r c)
    (t : r.tableOK c) (a : r.piece i) (zp : 0 < z) (zh : z ≤ r.h)
    (zm : i+z ≤ r.m) : r.partialCount c i z x ↔ L.Delta i (i+z) x := by
  rw [s.partial]
  have hi := (s.piece_iff.mp a).1
  rcases (pos_iff.mp s.hp).eq_or_lt with eq|l
  · have e : r.h = 1 := by counting
    have f : z = 1 := by counting
    subst z
    obtain ⟨w,b,p⟩ := cl i hi
    constructor
    · rintro (⟨_,_,d,r,m',g⟩|⟨h,_⟩)
      · obtain ⟨u,h,_⟩ := L.diff (show i ≤ i+1 from le_self_add) zm
        exact (inc_unique (increment_at L hi m' r h) g) ▸ h
      · exact (h e.le).elim
    · exact fun h => .inl ⟨e,rfl,w,b,p,increment_at L hi p b h⟩
  · have q : 1 < r.h := by counting
    constructor
    · rintro (⟨e,_⟩|⟨_,k,_,u,b,j,yj,y,_,h,g,p,mj,mu⟩)
      · exact (q e.le).elim
      have lo := (s.dictionary_iff L t q a h yj).mp mj
      have up := (s.dictionary_iff L t q a h b).mp mu
      have v := up.read g (k := 0) (by simp)
      rw [add_zero] at v
      exact v.take (lo.read g (by rw [min_eq_left (le_add_self.trans p.le),p]))
    · intro ax
      obtain ⟨k,b,h,_⟩ := s.find_key q cl hi
      obtain ⟨u,l,_,g⟩ := fill_exists r hi.le
      have zu : z ≤ u := by
        apply (add_le_add_iff_left i).mp
        rw [← (fill_iff ..).mp g]
        exact le_min (add_le_add_left zh i) zm
      obtain ⟨j,p⟩ := diff zu
      have jl := le_add_self.trans p.le
      obtain ⟨y,d⟩ := Rev.total L hi.le j
      have t' := ax.join (d.read g (by rw [min_eq_left jl,p]))
      have e : Rev L i u (x+y) :=
        ⟨u,l,g,0,nn _,by simp,by rw [add_zero]; exact t'⟩
      exact .inr ⟨q,k,b,u,l,j,jl.trans l,y,d.bound.2,h,g,p,
        (s.dictionary_iff L t q a h (jl.trans l)).mpr d,
        (s.dictionary_iff L t q a h l).mpr e⟩


end
end Rank.Engine


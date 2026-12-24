import SIT.FragWordSearch
import SIT.RowStream

/-!
# Extremal occurrences in words of nonstandard length

Search for the longest prefix or suffix next to a given subword. The
arithmetic formula only compares digits and products of bounded witnesses.
It infers powerhood from divisibility by a known radix scale. No induction on
the formula checker and no induction over words as external lists occurs.
-/
namespace SIT.FragWord
open Semantics Form
variable {D : Type} {M : Str D} {R : RingOps M}

section
variable (ind : Laws M)

theorem Word.left_le_cat_scale (u v : R.Word) :
    M.le u.scale (Word.cat ind u v).scale :=
  R.le_mul_of_pos_right _ ((R.pos_iff _).mpr v.scale_ne)

theorem Word.right_le_cat_scale (u v : R.Word) :
    M.le v.scale (Word.cat ind u v).scale :=
  R.le_mul_of_pos_left _ ((R.pos_iff _).mpr u.scale_ne)

theorem Word.left_lt_cat_scale (u v : R.Word) (ne : v ≠ (stream R ind).empty) :
    R.LT u.scale (Word.cat ind u v).scale := by
  have h := R.lt_of_le_of_ne ((R.one_le_iff _).mpr v.scale_ne)
    (fun e => ne ((RingOps.Word.eq_empty _).mpr e.symm))
  have g := (R.mul_lt_left _ _ u.scale u.scale_ne).mpr h
  rw [R.mul_one] at g
  exact g

end

variable (ind : Weak M)

/-- x is the total scale, a the total payload. Variables 2,3 denote x,a.
    Variables 4,5 denote 1,15; variables 6,7 are the needle scale and raw.
    Variables 8–11 are the radix witnesses for a prefix scale q. The
    variables 12–17 supply the suffix scale, prefix and suffix payloads,
    and the intermediate arithmetic values for concatenation. -/
def occurrenceMatrix (back : Bool) : Fm :=
  exs 2 [8,9,10,11,12,13,14,15,16,17]
    (conj (atom (.le 0 (if back then 12 else 8)))
    (conj (atom (.mul 8 9 2))
    (conj (atom (.mul 5 10 11))
    (conj (atom (.add 4 11 8))
    (conj (atom (.mul 6 12 9))
    (conj (neg (atom (.le 8 13)))
    (conj (atom (.mul 6 14 15))
    (conj (atom (.add 7 15 16))
    (conj (atom (.mul 8 16 17)) (atom (.add 13 17 3)))))))))))

theorem occurrence_shape (back : Bool) : FragScale.existentialPrefix (occurrenceMatrix back) = true := by
  cases back <;> decide
theorem occurrence_fresh (back : Bool) : 1 ∉ (occurrenceMatrix back).vars := by
  cases back <;> decide

def OccursAt (back : Bool) (p c : R.Word) (q : D) :=
  ∃ u v : R.Word, (if back then v.scale else u.scale) = q ∧ p = Word.cat ind u (Word.cat ind c v)

theorem occurs_bound {back : Bool} {p c : R.Word} {q : D} (occ : OccursAt ind back p c q) :
    M.le q p.scale := by
  obtain ⟨u,v,rfl,rfl⟩ := occ
  cases back
  · exact Word.left_le_cat_scale ind _ _
  · exact R.trans (Word.right_le_cat_scale ind c v) (Word.right_le_cat_scale ind _ _)

private def equations (back : Bool) (p c : R.Word) (h : D) : Prop :=
  ∃ q, M.le q p.scale ∧ ∃ r, M.le r p.scale ∧ ∃ u, M.le u p.scale ∧
  ∃ v, M.le v p.scale ∧ ∃ k, M.le k p.scale ∧ ∃ s, M.le s p.scale ∧
  ∃ t, M.le t p.scale ∧ ∃ m, M.le m p.scale ∧ ∃ n, M.le n p.scale ∧
  ∃ o, M.le o p.scale ∧ M.le h (if back then k else q) ∧ R.mulFn q r = p.scale ∧
    R.mulFn (R.emb 15) u = v ∧ R.addFn (R.emb 1) v = q ∧
    R.mulFn c.scale k = r ∧ ¬ M.le q s ∧ R.mulFn c.scale t = m ∧
    R.addFn c.raw m = n ∧ R.mulFn q n = o ∧ R.addFn s o = p.raw

private def args (p c : R.Word) : Val D
  | 2 => p.scale
  | 3 => p.raw
  | 4 => R.emb 1
  | 5 => R.emb 15
  | 6 => c.scale
  | _ => c.raw

set_option maxHeartbeats 2000000 in
private theorem read_equations (back : Bool) (p c : R.Word) (h : D) :
    M.sat (set (args p c) 0 h) (occurrenceMatrix back) ↔ equations back p c h := by
  classical
  cases back <;> simp [occurrenceMatrix, exs, Str.sat_conj, Str.sat, Str.atomic, Semantics.set,
    R.mul_iff, R.add_iff, equations, args]

private theorem occurrence_sound {back : Bool} {p c : R.Word} {h : D} (eq : equations back p c h) :
    ∃ q, M.le h q ∧ OccursAt ind back p c q := by
  obtain ⟨q,hq,r,hr,u,hu,v,hv,k,_,s,_,t,_,m,_,n,_,o,_,hg,eq,eu,ev,ek,hs,em,en,eo,er⟩ := eq
  have qrad := ((radix_at R ind p.radix q).mp ⟨hq,r,hr,u,hu,v,hv,eq,eu,ev⟩).1
  have rrad : R.Radix r := by
    obtain ⟨d,hd,e⟩ := radix_split R ind qrad p.radix hq
    exact R.mul_left_cancel qrad.1.1 (e.trans eq.symm) ▸ hd
  have krad : R.Radix k := by
    have hc : M.le c.scale r := R.dvd_le ⟨k,ek⟩ rrad.1.1
    obtain ⟨d,hd,e⟩ := radix_split R ind c.radix rrad hc
    exact R.mul_left_cancel c.scale_ne (e.trans ek.symm) ▸ hd
  have hs' : R.LT s q := hs
  have raw : R.block q s (R.block c.scale c.raw t) = p.raw := by
    rw [RingOps.block,RingOps.block,em,en,eo,er]
  have small : R.LT t k := by
    apply (R.block_lt_iff c.small).mp
    apply (R.block_lt_iff hs').mp
    rw [raw,ek,eq]
    exact p.small
  refine ⟨_,hg,⟨q,s,qrad,hs⟩,⟨k,t,krad,small⟩,rfl,RingOps.Word.ext ?_ raw.symm⟩
  change p.scale = R.mulFn q (R.mulFn c.scale k)
  rw [ek,eq]

private theorem occurrence_complete (back : Bool) (p c : R.Word) {h : D}
    (occ : ∃ q, M.le h q ∧ OccursAt ind back p c q) : equations back p c h := by
  obtain ⟨q,hq,a,b,rfl,rfl⟩ := occ
  let t := Word.cat ind c b
  let x := Word.cat ind a t
  have ab : M.le a.scale x.scale := Word.left_le_cat_scale ind _ _
  have tb : M.le t.scale x.scale := Word.right_le_cat_scale ind _ _
  have bb : M.le b.scale x.scale := R.trans (Word.right_le_cat_scale ind c b) tb
  obtain ⟨_,r,_,u,hu,v,hv,eq,eu,ev⟩ := (radix_at R ind x.radix _).mpr ⟨a.radix,ab⟩
  have tr := R.trans (R.le_of_lt t.small) tb
  have mp : M.le (R.mulFn c.scale b.raw) x.scale := R.trans (R.le_add_left _ c.raw) tr
  have op : M.le (R.mulFn a.scale t.raw) x.scale :=
    R.trans (R.le_add_left _ a.raw) (R.le_of_lt x.small)
  exact ⟨_,ab,_,tb,_,hu,_,hv,_,bb,_,R.trans (R.le_of_lt a.small) ab,
    _,R.trans (R.le_of_lt b.small) bb,_,mp,_,tr,_,op,hq,rfl,eu,ev,rfl,a.small,rfl,rfl,rfl,rfl⟩

theorem occurrence_sat (back : Bool) (p c : R.Word) (h : D) :
    M.sat (set (args p c) 0 h) (occurrenceMatrix back) ↔ ∃ q, M.le h q ∧ OccursAt ind back p c q :=
  (read_equations back p c h).trans ⟨occurrence_sound ind, occurrence_complete ind back p c⟩

theorem maximal_occurrence (back : Bool) {p c : R.Word} (ex : ∃ q, OccursAt ind back p c q) :
    ∃ u v, p = Word.cat ind u (Word.cat ind c v) ∧
      ∀ i j, p = Word.cat ind i (Word.cat ind c j) →
        M.le (if back then j.scale else i.scale) (if back then v.scale else u.scale) := by
  obtain ⟨_,⟨u,v,rfl,eq⟩,hi⟩ := greatest R ind p.scale (args p c) (occurrenceMatrix back)
    (occurrence_shape back) (occurrence_fresh back) (occurrence_sat ind back p c) ex
    (fun _ => occurs_bound ind)
  exact ⟨u,v,eq,fun i j e => hi _ ⟨i,j,rfl,e⟩⟩

theorem last_cut (p : R.Word) :
    let S := stream R ind
    ∃ r a, S.breakAt r ∧ S.clean a ∧ p = S.cat r a := by
  let S := stream R ind
  by_cases hc : S.clean p
  · exact ⟨S.empty,p,Or.inl rfl,hc,(S.leftId _).symm⟩
  obtain ⟨a,b,he⟩ := Classical.byContradiction hc
  have ex : ∃ q, OccursAt ind false p S.sep q :=
    ⟨_,a,b,rfl,he.trans (S.assoc a S.sep b)⟩
  obtain ⟨u,v,e,hi⟩ := maximal_occurrence ind false ex
  have ep : p = S.cat (S.cat u S.sep) v := e.trans (S.assoc _ _ _).symm
  refine ⟨_,v,Or.inr ⟨u,rfl⟩,?_,ep⟩
  rintro ⟨r,t,eq⟩
  have e' : p = S.cat (S.cat (S.cat u S.sep) r) (S.cat S.sep t) := by
    rw [ep,eq]
    repeat rw [S.assoc]
  exact R.lt_of_lt_of_le (Word.left_lt_cat_scale ind u S.sep S.nonempty)
    (Word.left_le_cat_scale ind _ r) (hi _ _ e')

theorem last_line {p : R.Word} (h : (stream R ind).breakAt p) :
    let S := stream R ind
    p = S.empty ∨ ∃ r a, S.breakAt r ∧ S.clean a ∧ p = S.push r a := by
  rcases h with h | ⟨w,hw⟩
  · exact Or.inl h
  · obtain ⟨r,a,hr,ha,rfl⟩ := last_cut ind w
    exact Or.inr ⟨r,a,hr,ha,hw⟩

end SIT.FragWord

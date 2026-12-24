import Equiv.Slim

/-! Any valid geometric certificate at a nonlogarithmic index has too many
well-separated bit changes for a payload word in the finite-band domain. -/

namespace Rank.Face
open SIT SIT.FragBuss SIT.Sharp SIT.FragLengthGraph Blocks SIT.Presentation.Bands

variable {K D : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  {A : Binary K} {R : Ops D} (V : Face A R) (G : Grid A) {x y j k p u m t : D}

def eligible (m t j : D) : Prop :=
  ∃ p, V.theory.ring.Pow p ∧ Mark V.theory m p ∧ FragLengthGraph.Field V.theory t p j

variable {V G}

theorem transition (e : V.eligible m t j) (g : Good V.theory m t)
    (l : V.small G j) (big : ¬Modest G.L (V.val j)) :
    ∃ i, A.active (V.val t) i ∧ Modest G.L |V.val j-i| := by
  obtain ⟨p,h,b,f⟩ := e
  have a := jump_of_cert V.theory (j := j) (p := p) ⟨m,t,h,b,f,g⟩
  have s := ((field_bits V.theory a).mp f).2
  have lt : ¬ R.le j (R.len j) := fun w => big (l.length.mono ((V.order ..).mp w))
  obtain z|⟨k,eq,hk⟩ := V.high j
  · have u := (len_zero_iff V.theory j).mp z
    apply (big _).elim
    rw [u,V.zero]
    exact .zero _
  have sub : V.val k ≤ V.val (R.len j) := by rw [eq,V.succ]; linarith
  have b1 := (s k (fun w => lt (V.theory.discrete.trans w ((V.order ..).mpr sub)))).mpr hk
  have b0 : ¬Bit R t (R.add j (R.len j)) :=
    fun h => bit_lt V.theory ((s _ lt).mp h) (V.theory.discrete.refl _)
  rw [V.read_bit,V.add] at b1 b0
  rw [eq,V.succ,← add_assoc] at b0
  refine ⟨V.val j+V.val k,⟨A.add (V.int _) (V.int _),add_nonneg (V.nn _) (V.nn _),
    .inr (A.changed (A.add (V.int _) (V.int _)) (fun e => b0 (e.mp b1)))⟩,?_⟩
  rw [show V.val j-(V.val j+V.val k) = - V.val k by ring,abs_neg,abs_of_nonneg (V.nn _)]
  exact l.length.mono sub

theorem predecessor_mark (e : V.eligible m t j) (g : Good V.theory m t)
    (big : ¬Modest G.L (V.val j)) :
    ∃ k, V.eligible m t k ∧ V.val k+V.val k ≤ V.val j ∧
      V.val j ≤ V.val k+V.val k+1 ∧ ¬Modest G.L (V.val k) := by
  obtain ⟨p,h,b,f⟩ := e
  obtain ⟨a,u,r⟩ := g _ h b
  rw [u.unique f] at r
  rcases r with ⟨_,e⟩|⟨q,k,hq,_,mq,fq,d⟩
  · apply (big _).elim
    rw [e,V.theory.emb_zero,V.zero]
    exact .zero _
  have v : V.val k+V.val k ≤ V.val j ∧ V.val j ≤ V.val k+V.val k+1 := by
    rcases d with ⟨_,e⟩|⟨_,e⟩
    · rw [e,V.theory.add_eq,V.add]
      constructor <;> linarith
    · rw [e,V.theory.add_eq,V.theory.add_eq,V.theory.emb_one,V.add,V.add,V.one]
      constructor <;> linarith
  exact ⟨k,⟨q,hq,mq,fq⟩,v.1,v.2,fun w => big (((w.add w).add
    ((Modest.base _).mono G.nl)).mono v.2)⟩

theorem finite_predecessors (g : Good V.theory m t) (S : Finset K)
    (l : V.small G j) (e : V.eligible m t j)
    (cover : ∀ i, V.val i ≤ V.val j → V.eligible m t i → ¬Modest G.L (V.val i) →
      ∃ c ∈ S, Modest G.L |V.val i-c|) :
    Modest G.L (V.val j) := by
  classical
  induction S using Finset.strongInductionOn generalizing j with
  | _ S ih =>
    by_contra big
    obtain ⟨c,hc,a⟩ := cover _ le_rfl e big
    obtain ⟨k,u,lo,_,large⟩ := predecessor_mark e g big
    have le : V.val k ≤ V.val j := by linarith [V.nn k]
    apply large
    refine ih (S.erase c) (Finset.erase_ssubset hc) (l.mono le) u ?_
    intro i hi r n
    obtain ⟨d,v,b⟩ := cover _ (hi.trans le) r n
    refine ⟨d,Finset.mem_erase.mpr ⟨?_,v⟩,b⟩
    rintro rfl
    apply large
    apply (a.add b).mono
    linarith [le_abs_self (V.val j-d),neg_le_abs (V.val i-d)]

theorem no_large_field (e : V.eligible m t j) (g : Good V.theory m t)
    (l : V.small G j) (h : V.few G t) : Modest G.L (V.val j) := by
  obtain ⟨S,cover⟩ := h.2
  refine finite_predecessors g S l e ?_
  intro i hi r n
  obtain ⟨k,v,q⟩ := transition r g (l.mono hi) n
  obtain ⟨c,u,a⟩ := cover k v
  exact ⟨_,u,(q.add a).mono (abs_sub_le ..)⟩

theorem slim_bound (V : Face A R) (G : Grid A)
    (σ : Semantics.Val (V.slim G).El)
    (s : (V.slim G).ops.graphs.sat σ lengthF) :
    Modest G.L (V.val (σ 3).val) := by
  let U := V.slim G
  have eq := U.sound_length V.theory σ s
  obtain ⟨p,_,_,proof⟩ := (Geometric.spec_read (U.basic V.theory.toBasic) σ).mp s
  obtain ⟨m,t,_,ht,b,w,c,g⟩ := (U.evidence V.theory _ _).mp proof
  refine no_large_field ⟨p.val,b,w,c⟩ g ?_ ht
  rw [← eq]
  exact few.length (σ 2).2

end Rank.Face

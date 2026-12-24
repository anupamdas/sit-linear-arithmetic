import SIT.FragCalcNameType

/-!
# Ordinary name certificates for arithmetic instruction guards

A guard operand is an actual name, distinct from the four reserved
registers. The negative tests have explicit ordinary proof words.
-/
namespace SIT.FragNode.Names
open Form Semantics FragBuss FragModal FragModal.Replay FragPositive
open FragName.Templates FragCheck.GuardBridge FragDef Words FragPresentation.GuardWord
open Patterns (chain)
open FragModal.Model (print)
noncomputable section

variable {D : Type} {R : Ops D} {i : Nat} {H : R.Models i} {hi : 1 ≤ i}
  {W : List Nat} {C E K : Nat} {v w x y a q : H.ring.Word}

def isActive : Graph [0] (coded (fun _ => Active)) :=
  unaryGraph _ (fun h => h.active_def)

theorem literal_available (hi : 1 ≤ i) (hw : 0 ∉ W) (j : Nat) :
    ∃ C, ∀ {D : Type} {R : Ops D} {H : R.Models i} {q x a : H.ring.Word} {K : Nat},
      graph W (words H hi) (H.ring.word (varWord j)) x →
      R.le (H.ring.word (varWord j)).scale (FragModal.Replay.weight (bundle H hi) a) → C ≤ K →
      Available (hp hi) (table H hi) K q a (nameLiteral (m := bundle H hi) (hp hi) j x) := by
  obtain ⟨C,h⟩ := literal (hp hi) hw j
  refine ⟨C,?_⟩
  intro D R H q x a K g le lk
  obtain ⟨_,⟨_,_,tr,b⟩,rfl⟩ := unwrapped g
  exact (h (closed H hi FragU.cleanLength (length_meaning H hi)) tr b).available le lk

def ActiveProof (hi : 1 ≤ i) (W : List Nat) (E : Nat) :=
  ∀ {D : Type} {R : Ops D} {H : R.Models i} {v x q a : H.ring.Word},
    graph W (words H hi) v x → Active (m := words H hi) v →
    R.le v.scale (FragModal.Replay.weight (bundle H hi) a) →
    Available (hp hi) (table H hi) E q a
      (FragNode.line (m := bundle H hi) (hp hi) isActive.body x)

theorem ActiveProof.available (c : ActiveProof hi W E)
    (h : graph W (words H hi) v x) (hv : Active (m := words H hi) v)
    (lv : R.le v.scale (FragModal.Replay.weight (bundle H hi) a)) (lk : E ≤ K) :
    Available (hp hi) (table H hi) K q a
      (FragNode.line (m := bundle H hi) (hp hi) isActive.body x) :=
  fun _ e g => (c h hv lv _ e g).raise lk

def noName (j : Nat) (Q : Family) := all 0 (imp (Q 0) (neg (numeral j).embed))

def activePre (Q : Family) := [NodeCert.cert isName.body Q,
    noName 1 Q, noName 2 Q, noName 3 Q, noName 4 Q]

def activeEnd (Q : Family) := NodeCert.cert isActive.body Q

theorem active_provable (hi : 1 ≤ i) :
    FragCalc.Provable (T i).allowed (T i).axioms
      (chain (activePre (hole false)) (activeEnd (hole false))) := by
  have wf (j) : (noName j (hole false)).WF := ⟨trivial,(Aux.wf_embed _).mpr (Numeral.wf ..)⟩
  refine complete_aux ⟨NodeCert.cert_wf isName.wf (fun _ => trivial), wf 1, wf 2, wf 3, wf 4,
    NodeCert.cert_wf isActive.wf (fun _ => trivial)⟩ ?_
  intro D R H U σ base e1 e2 e3 e4
  let m := words H hi
  have nm := (FragNode.sat_cert (m := m) U σ isName (A := hole false)
    (p := U false) (fun _ _ => Iff.rfl)).mp base
  apply (FragNode.sat_cert (m := m) U σ isActive (A := hole false)
    (p := U false) (fun _ _ => Iff.rfl)).mpr
  refine ⟨nm.1,?_⟩
  intro a ha
  obtain ⟨⟨v,hv,hn⟩,u⟩ := nm.2 a ha
  have ne {j} (e : Aux.sat m.M U σ (noName j (hole false))) :
      v ≠ m.R.word (varWord j) := by
    intro g
    apply e a ha
    apply (Aux.sat_embed ..).mpr
    apply (m.R.toStandard.num_iff ..).mpr
    rw [set_self,← hv,g,m.R.word_code]
  exact ⟨⟨v,hv,hn,ne e1,ne e2,ne e3,ne e4⟩,u⟩

def wrappedArg (W : List Nat) := FragName.Templates.arg (prev W false)

theorem active_stable (hi : 1 ≤ i) :
    ∃ xs : List Nat, ∀ W, (∀ j ∈ xs, j ≠ 0 → j ∈ W) →
      FragCalc.Stable (T i).allowed (T i).axioms
        (chain (activePre (wrappedArg W)) (activeEnd (wrappedArg W))) := by
  obtain ⟨xs,h⟩ := FragCalc.stable_template (active_provable hi) 0
  refine ⟨xs,?_⟩
  intro W cover
  have g := h W cover
  simp only [activePre,activeEnd,chain,List.foldr,noName,NodeCert.cert,ex,conj,
    Form.eq,subst,subst_embed] at g
  exact g

theorem active_apply {j A B C D' K : Nat} (ct : Typed hi W j)
    (u : FragCheck.GuardBridge.Test hi FragU.cleanLength W 1 A)
    (v : FragCheck.GuardBridge.Test hi FragU.cleanLength W 2 B)
    (w : FragCheck.GuardBridge.Test hi FragU.cleanLength W 3 C)
    (z : FragCheck.GuardBridge.Test hi FragU.cleanLength W 4 D')
    (rate : FragCalc.Stable.Rate (hp hi) (cost W) (j+A+B+C+D') K
      (activePre (wrappedArg W)) (activeEnd (wrappedArg W))) :
    ActiveProof hi W K := by
  intro D R H b x q a g h le q' _ hq
  obtain ⟨y,dy,ex⟩ := unwrapped g
  have c := closed H hi FragU.cleanLength (length_meaning H hi)
  let f : Bool → H.ring.Word := fun _ => y
  obtain ⟨_,ok,ly⟩ := FragName.Templates.Describes.out dy
  have ly' : R.le y.scale (power H.ring (FragModal.Replay.weight (bundle H hi) a) (cost W+1)) :=
    H.ring.trans ly (H.ring.trans (power_le_power (m := bundle H hi) b
      (show budget W ≤ cost W+1 by unfold cost; omega)) (power_mono (R := H.ring) le _))
  have t := rate c (f := f) hq (fun _ => ok.1) (fun _ => ok.2) (fun _ => ly')
  have eq : print (m := bundle H hi) (hp hi) f (prev W false) = x :=
    (print_prev (m := bundle H hi) (hp hi) W f false).trans ex.symm
  rw [activeEnd,wrappedArg,FragName.Templates.arg,line_print (hp := hp hi),eq] at t
  apply t
  have no {k J} (test : FragCheck.GuardBridge.Test hi FragU.cleanLength W k J)
      (ne : b ≠ H.ring.word (varWord k)) (lk : J ≤ j+A+B+C+D') :
      Available (hp hi) (table H hi) (j+A+B+C+D') q' a
        (print (m := bundle H hi) (hp hi) f (noName k (wrappedArg W))) := by
    have e : print (m := bundle H hi) (hp hi) f (noName k (wrappedArg W)) =
        deny (m := bundle H hi) (hp hi) k x := by
      rw [← eq]
      simp only [noName,deny,wrappedArg,FragName.Templates.arg,Logic.atVar,if_true,fol,
        print,Model.print_embed]
    rw [e]
    exact ((graph_test test g).2 ne).available le lk
  intro F hF
  simp only [activePre,List.mem_cons,List.not_mem_nil,or_false] at hF
  rcases hF with rfl|rfl|rfl|rfl|rfl
  · rw [line_print (hp := hp hi),eq]
    exact ct.available (b := false) g (by simp) le (by omega)
  · exact no u h.2.1 (by omega)
  · exact no v h.2.2.1 (by omega)
  · exact no w h.2.2.2.1 (by omega)
  · exact no z h.2.2.2.2 (by omega)

theorem active_blocks (hi : 1 ≤ i) :
    ∃ xs : List Nat, ∀ W, 0 ∉ W → (∀ j ∈ xs, j ≠ 0 → j ∈ W) →
      ∃ E, ActiveProof hi W E := by
  obtain ⟨ts,ht⟩ := table_blocks hi
  obtain ⟨bs,hb⟩ := active_stable hi
  obtain ⟨xs,hx⟩ := exclude_stable (T i) 2
  obtain ⟨ys,hy⟩ := exclude_stable (T i) 3
  obtain ⟨zs,hz⟩ := exclude_stable (T i) 4
  refine ⟨ts++bs++xs++ys++zs,?_⟩
  intro W hw g
  obtain ⟨_,_,_,A,j,_,sep,_,u,c⟩ := ht W hw (fun a ha => g a (by simp [ha]))
  obtain ⟨B,v⟩ := tests_for hi FragU.cleanLength hw sep (hx W (fun a ha => g a (by simp [ha])))
  obtain ⟨C,w⟩ := tests_for hi FragU.cleanLength hw sep (hy W (fun a ha => g a (by simp [ha])))
  obtain ⟨D,z⟩ := tests_for hi FragU.cleanLength hw sep (hz W (fun a ha => g a (by simp [ha])))
  obtain ⟨E,f⟩ := ((hb W (fun a ha => g a (by simp [ha]))).fits (hp hi)).emit
    (cost W) (j+A+B+C+D)
  exact ⟨E,active_apply c u v w z f⟩

end
end SIT.FragNode.Names

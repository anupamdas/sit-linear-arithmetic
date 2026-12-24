import SIT.FragModalReady
import SIT.FragNodeBasic
import SIT.FragAxiomFrame
import SIT.FragCalcNameType
import SIT.FragNodeCertify

/-!
# From individual printed certificates to positive introspection

All costs precede the arbitrary model. The hypotheses concern a single
marked constructor or a single instance of one fixed schematic axiom.
The table, chronological replay, cache and terminal proof are constructed
here with the level's own arithmetic checker.
-/
namespace SIT.FragPositive.Replay
open FragBuss FragModal FragModal.Replay FragNode FragNode.Pass FragNode.Names Binary
open FragCheck.GuardBridge (base schema)
open FragAxiom (Scheme concrete)
open Words Form
noncomputable section

variable {i C K : Nat} {W : List Nat} {A : Fm}

def Covers (W xs : List Nat) := ∀ j ∈ xs, j ≠ 0 → j ∈ W

def Nodes (hi : 1 ≤ i) (A : Fm) (W : List Nat) (C : Nat) :=
  ∀ {D : Type} {R : Ops D} (H : R.Models i) {p : H.ring.Word},
    (stream H hi).accept (table H hi) p (H.ring.word (word A)) →
    ∀ n, Produce i C W (radius A) (words H hi) n p

def Frame (hi : 1 ≤ i) (W : List Nat) (K : Nat) (s : Scheme) :=
  ∀ {D : Type} {R : Ops D} (H : R.Models i) {n : D} {A : Fm} {p t q : H.ring.Word},
    Full W (radius A) (m := words H hi) n p t →
    invariant i (m := words H hi) t q →
    ∀ ρ : FragAxiom.Env (concrete H hi), s.root.checks ρ → s.sep ρ →
      (stream H hi).member p (s.root.eval ρ) →
      Emits (m := bundle H hi) (hp hi) (table H hi) K q (s.root.eval ρ)
        (read H hi t (s.root.eval ρ))

def Frames (hi : 1 ≤ i) :=
  ∀ s : Scheme, s.good → ∃ xs, ∀ W, 0 ∉ W → Covers W xs → ∃ K, Frame hi W K s

theorem frame_rates {hi : 1 ≤ i} (blocks : Frames hi) (ss : List Scheme)
    (ok : ∀ s ∈ ss, s.good) :
    ∃ xs, ∀ W, 0 ∉ W → Covers W xs → ∃ K, ∀ s ∈ ss, Frame hi W K s := by
  induction ss with
  | nil => exact ⟨[],fun _ _ _ => ⟨0,by simp⟩⟩
  | cons s ss ih =>
    obtain ⟨xs,x⟩ := blocks s (ok s (by simp))
    obtain ⟨ys,y⟩ := ih (fun t h => ok t (by simp [h]))
    refine ⟨xs ++ ys,?_⟩
    intro W hw cover
    obtain ⟨a,ha⟩ := x W hw (fun j p => cover j (List.mem_append_left _ p))
    obtain ⟨b,hb⟩ := y W hw (fun j p => cover j (List.mem_append_right _ p))
    refine ⟨max a b,?_⟩
    intro t ht D R H n A p u q full inv ρ chk sep line
    rcases List.mem_cons.mp ht with rfl|h
    · exact (ha H (A := A) full inv ρ chk sep line).raise (Nat.le_max_left _ _)
    exact (hb t h H (A := A) full inv ρ chk sep line).raise (Nat.le_max_right _ _)

theorem axioms {hi : 1 ≤ i} (blocks : Frames hi) :
    ∃ xs, ∀ W, 0 ∉ W → Covers W xs → ∃ B,
    ∀ {D : Type} {R : Ops D} (H : R.Models i) {n : D} {A : Fm} {p t q : H.ring.Word},
      Full W (radius A) (m := words H hi) n p t →
      invariant i (m := words H hi) t q → Axioms H hi B p t q := by
  obtain ⟨ss,hs,all⟩ := FragAxiom.schemes
  obtain ⟨xs,x⟩ := frame_rates blocks ss hs
  refine ⟨xs,?_⟩
  intro W hw cov
  obtain ⟨a,ha⟩ := x W hw cov
  obtain ⟨b,hb⟩ := basic_emission hi hw
  refine ⟨max a b,?_⟩
  intro D R H n A p t q full inv f u mem ax pref gu
  rcases all (m := concrete H hi) (a := f) ax with h|⟨s,hs',ρ,chk,sep,rfl⟩
  · exact (hb H (A := A) full mem h gu).raise (Nat.le_max_right _ _)
  have hu : good i (m := words H hi) u := by
    unfold good labels words
    rw [FragU.Checker.labels_eq H hi FragU.cleanLength (length_meaning H hi)]
    exact gu
  exact (ha s hs' H (A := A) full ⟨hu,inv.2.extend pref⟩ ρ chk sep mem).raise
    (Nat.le_max_left _ _)

theorem first_pass {hi : 1 ≤ i} (hw : 0 ∉ W) (nodes : Nodes hi A W C) :
    ∃ k, ∀ {D : Type} {R : Ops D} (H : R.Models i) {p : H.ring.Word},
      (stream H hi).accept (table H hi) p (H.ring.word (word A)) →
      ∃ t q : H.ring.Word,
        Full W (radius A) (m := words H hi) (power H.ring p.scale k) p t ∧
        invariant i (m := words H hi) t q ∧ R.le q.scale (power H.ring p.scale k) := by
  obtain ⟨E,fallback⟩ := fallback_rate hi hw
  let J := max E C
  let k := FragTable.degree (depth (radius A)) (rowRate i J W)
  refine ⟨k,?_⟩
  intro D R H p src
  have sp : good i (m := words H hi) p := by
    unfold good labels words
    rw [FragU.Checker.labels_eq H hi FragU.cleanLength (length_meaning H hi)]
    exact src.1
  obtain ⟨t,_,q,hq,full,inv⟩ := build_proof H hi
    ((nodes H src (power H.ring p.scale k)).raise (Nat.le_max_right E C))
    (fallback H (Nat.le_max_left E C)) sp (H.ring.refl _)
  exact ⟨t,q,full,inv,hq⟩

theorem polynomial {hi : 1 ≤ i}
    (nodes : ∃ xs, ∀ W, 0 ∉ W → Covers W xs → ∃ C, Nodes hi A W C)
    (blocks : Frames hi) :
    ∃ d, (T i).Proves (UniformB.replaySentence (checker i) A d) := by
  obtain ⟨xs,x⟩ := nodes
  obtain ⟨ys,y⟩ := axioms blocks
  obtain ⟨zs,z⟩ := Binary.library hi
  obtain ⟨us,u⟩ := Names.table_blocks hi
  let W := (xs ++ ys ++ zs ++ us).filter (· != 0)
  have hw : 0 ∉ W := by simp [W]
  obtain ⟨C,nodes⟩ := x W hw (fun j h ne => by simp [W,h,ne])
  obtain ⟨B,ax⟩ := y W hw (fun j h ne => by simp [W,h,ne])
  have lib := z W hw (fun j h ne => by simp [W,h,ne])
  obtain ⟨_,_,_,_,_,names,_⟩ := u W hw (fun j h ne => by simp [W,h,ne])
  obtain ⟨k,build⟩ := first_pass hw nodes
  obtain ⟨J,steps⟩ := Binary.ready hi lib names B k (radius A) A
    (by unfold radius Marking.depth; omega)
  have tail := last_imp FragU.cleanLength hi hw (checker i) A
  obtain ⟨d,run⟩ := fixed_poly (hp hi) A tail k J
  refine ⟨d,(equivalent hi (UniformB.replaySentence_wf (checker i) A d)).mpr ?_⟩
  intro D R H σ
  apply (sat_replay (checker i) H.ring A d σ).mpr
  intro n pr
  have reader := reads hi H (length_meaning H hi)
  obtain ⟨p,rfl,src⟩ := (reader.cert n A).mp pr
  obtain ⟨t,s,full,inv,le⟩ := build H src
  have ready := steps H src full inv le (ax H (A := A) full inv)
  have cl := FragCheck.GuardBridge.closed H hi FragU.cleanLength (length_meaning H hi)
  obtain ⟨q,bq,hq⟩ := run H hi (base H FragU.cleanLength (length_meaning H hi))
    (schema H FragU.cleanLength (length_meaning H hi)) (cl.toCorrect.labels (hp hi)) src ready
  exact ⟨q.code,bq,(reader.cert q.code _).mpr ⟨q,rfl,hq⟩⟩

theorem d3 {hi : 1 ≤ i}
    (nodes : ∃ xs, ∀ W, 0 ∉ W → Covers W xs → ∃ C, Nodes hi A W C)
    (blocks : Frames hi) :
    (T i).Proves (imp (box i A) (box i (box i A))) := by
  obtain ⟨_,pr⟩ := polynomial nodes blocks
  have wf := (Fixed.withChecker (checker i)).wellFormed
  refine (equivalent hi (A := imp (box i A) (box i (box i A)))
    ⟨(wf.box _).1,(wf.box _).1⟩).mpr ?_
  intro D R H
  exact (reads hi H (length_meaning H hi)).d3
    (FragCalc.sound (base H FragU.cleanLength (length_meaning H hi))
      (schema H FragU.cleanLength (length_meaning H hi)) pr)

theorem sit {hi : 1 ≤ i}
    (nodes : ∃ xs, ∀ W, 0 ∉ W → Covers W xs → ∃ C, Nodes hi (G i) W C)
    (blocks : Frames hi) :
    (T i).Proves (SITFormula (checker i)) := sit_of_d3 hi (d3 nodes blocks)

end
end SIT.FragPositive.Replay

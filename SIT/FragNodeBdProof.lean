import SIT.FragNodeBd
import SIT.FragCalcAtom

/-!
# A ternary template for bounded quantifier certificates

Two name certificates and one formula certificate supply unique codes.
The additional premises are precisely the name comparison and the
signed tests obtained by inverting the desired certificate.
-/
namespace SIT.FragNode.Pass.Bd
open Form Semantics FragScan FragPositive
open FragTable (Model)
open FragScan.Grammar (tallies)
open Atomic (J F arg raw raw_wf fresh prev wrapped output wordOf)
open NodeCert (cert_wf)
open Patterns (chain)
noncomputable section
variable {m : Model} {i : Nat} {r : Request}

def extra (r : Request) (p : J → Nat → F) :=
  if separate r then all 0 (imp (p 0 0) (neg (p 1 0))) else NodeCert.cert isForm.body (p 2)

def premises (i : Nat) (r : Request) (p : J → Nat → F) :=
  NodeCert.cert (Names.varType (avoid r)) (p 0) ::
  NodeCert.cert (Names.varType (avoid r)) (p 1) ::
  NodeCert.cert isForm.body (p 2) :: extra r p ::
  (children i r).map (fun t => NodeCert.cert (test i t) (p 2))

def goal (i : Nat) (r : Request) := NodeCert.cert (test i r) (Atomic.arg (raw .bd))

private theorem extract {Q : Test} {p : m.D → Prop} (c : State m Q p) :
    ∃ v : m.R.Word, Q m v ∧ ∀ a, p a ↔ a = v.code := by
  obtain ⟨a,ha⟩ := c.1
  obtain ⟨⟨v,e,h⟩,un⟩ := c.2 a ha
  exact ⟨v,h,fun b => ⟨fun g => (un _ g).symm.trans e.symm,fun g => (g.trans e).symm ▸ ha⟩⟩

private theorem chain_wf {l : List F} {a : F} (hl : ∀ z ∈ l, z.WF) (ha : a.WF) :
    (chain l a).WF := by
  induction l with
  | nil => exact ha
  | cons x xs ih =>
    exact ⟨hl _ (List.mem_cons_self ..),ih (fun z hz => hl _ (List.mem_cons_of_mem _ hz))⟩

private theorem chain_sem {D : Type} {M : Str D} {U : J → D → Prop} {σ : Val D}
    {l : List F} {a : F}
    (h : (∀ z ∈ l, Aux.sat M U σ z) → Aux.sat M U σ a) :
    Aux.sat M U σ (chain l a) := by
  induction l with
  | nil => exact h (by simp)
  | cons x xs ih =>
    intro hx
    apply ih
    intro g
    apply h
    intro z hz
    rcases List.mem_cons.mp hz with rfl|hm
    · exact hx
    · exact g _ hm

theorem proof (hi : 1 ≤ i) (hr : allowed i r) :
    FragCalc.Provable (T i).allowed (T i).axioms (chain (premises i r hole) (goal i r)) := by
  have wf (j) := cert_wf (Names.varType_wf (avoid r)) (p := hole (P := J) j) (fun _ => trivial)
  have w := cert_wf isForm.wf (p := hole (P := J) 2) (fun _ => trivial)
  have we : (extra r hole).WF := by
    unfold extra
    split
    · exact ⟨trivial,trivial⟩
    · exact w
  have body (j) : (Atomic.arg (raw .bd) j).WF := by
    unfold Atomic.arg Logic.atVar
    split
    · exact raw_wf _
    · exact ⟨trivial,raw_wf _⟩
  have ok (t) : (test i t).WF := (classifies i t).symm ▸ (classifier i t).wf
  refine complete_aux ⟨wf 0,wf 1,w,we,chain_wf ?_ (cert_wf (ok r) body)⟩ ?_
  · intro y hy
    obtain ⟨t,_,rfl⟩ := List.mem_map.mp hy
    exact cert_wf (ok t) (fun _ => trivial)
  intro D R H U σ x y z sep
  let m := words H hi
  have cn (j : J) := sat_cert (m := m) U σ (Names.judge (avoid r)) (A := hole j)
    (p := U j) (fun _ _ => Iff.rfl)
  obtain ⟨v,⟨hv,dv⟩,u⟩ := extract ((cn 0).mp x)
  obtain ⟨w,⟨hw,dw⟩,t⟩ := extract ((cn 1).mp y)
  obtain ⟨a,ha,g⟩ := extract ((sat_cert (m := m) U σ isForm (A := hole 2)
    (p := U 2) (fun _ _ => Iff.rfl)).mp z)
  have ne : separate r → v ≠ w := by
    intro h e
    rw [extra,if_pos h] at sep
    exact sep v.code ((u _).mpr rfl) ((t _).mpr (congrArg (fun y : m.R.Word => y.code) e))
  let f (j : J) := if j = 0 then v else if j = 1 then w else a
  have e (j : J) : ∀ x, U j x ↔ x = (f j).code := by
    have e := (by decide : ∀ j : J, j = 0 ∨ j = 1 ∨ j = 2) j
    rcases e with rfl|rfl|rfl
    · exact u
    · exact t
    · exact g
  have argSem (τ : Val m.D) (j) :
      Aux.sat m.M U τ (Atomic.arg (raw .bd) j) ↔ τ j = (wordOf .bd f).code := by
    have l := Atomic.sat_raw (w := f) (U := U) .bd e
    unfold Atomic.arg Logic.atVar
    split
    · next h => rw [h]; exact l τ
    · next h => simp [fol,Aux.sat,Str.atomic,Form.eq,h,l]
  apply chain_sem (l := (children i r).map (fun j => NodeCert.cert (test i j) (hole (2 : J))))
  intro hs
  rw [goal,classifies]
  apply (sat_cert (m := m) U σ (classifier i r)
    (p := fun x => x = (wordOf .bd f).code) argSem).mpr
  refine ⟨⟨_,rfl⟩,fun _ h => ⟨⟨_,h.symm,?_⟩,fun _ k => h.trans k.symm⟩⟩
  apply (requirements hv hw ha i r).mpr
  refine ⟨hr,dv,dw,ne,?_⟩
  intro j hj
  have fact := hs _ (List.mem_map.mpr ⟨j,hj,rfl⟩)
  rw [classifies] at fact
  have c := (sat_cert (m := m) U σ (classifier i j)
    (A := hole 2) (p := U 2) (fun _ _ => Iff.rfl)).mp fact
  obtain ⟨p,k,q⟩ := (c.2 _ ((g a.code).mpr rfl)).1
  exact FragWord.Word.code_inj m.ind k ▸ q

open FragPositive.Binary (cert_sub)
open FragCalc.Stable (Rate)

def assumptions (W : List Nat) (i : Nat) (r : Request) :=
  premises i r (fun j => Atomic.arg (prev W j))

private theorem premise_sub (W : List Nat) (i : Nat) (r : Request) :
    (premises i r hole).map (·.subst (pass W 0)) = assumptions W i r := by
  unfold assumptions premises extra
  split <;> simp only [List.map_cons,List.map_map,Function.comp_def,subst,cert_sub] <;> rfl

private theorem post (ps : List F) {A B : F}
    (h : FragCalc.Stable (T i).allowed (T i).axioms (imp A B)) :
    FragCalc.Stable (T i).allowed (T i).axioms (imp (chain ps A) (chain ps B)) := by
  induction ps with
  | nil => exact h
  | cons p _ ih => exact (FragCalc.Stable.core _ _ _).post ih p

theorem stable (hi : 1 ≤ i) (hr : allowed i r) :
    ∃ xs : List Nat, ∀ W, 0 ∉ W → (∀ j ∈ xs, j ≠ 0 → j ∈ W) →
      FragCalc.Stable (T i).allowed (T i).axioms
        (chain (assumptions W i r) (output W .bd i r)) := by
  obtain ⟨xs,h⟩ := FragCalc.stable_template (proof hi hr) 0
  refine ⟨xs,?_⟩
  intro W hw cover
  have wf : (test i r).WF := (classifies i r).symm ▸ (classifier i r).wf
  have e := FragCalc.Stable.rewrap_context (ι := (T i).allowed) (b := (T i).axioms)
    (W := W) 0 (NodeCert.cert (test i r) (hole (0 : J)))
    (cert_wf wf (fun _ => trivial)) (fun _ => raw .bd)
    (fun _ => raw_wf _) (fun _ j hj => fresh _ (fun p => hw (p ▸ hj)))
  rw [cert_sub,cert_sub] at e
  have out : FragCalc.Stable (T i).allowed (T i).axioms
      (imp ((goal i r).subst (pass W 0)) (output W .bd i r)) := by
    rw [goal,cert_sub]
    exact (FragCalc.Stable.modal _ _ J).eqv_fwd e
  have g := h W cover
  have eq (l : List F) : (chain l (goal i r)).subst (pass W 0) =
      chain (l.map (·.subst (pass W 0))) ((goal i r).subst (pass W 0)) := by
    induction l with
    | nil => rfl
    | cons _ _ ih => exact congrArg (Form.imp _) ih
  rw [eq,premise_sub] at g
  exact (post (i := i) _ out).mp g

def Rules (hi : 1 ≤ i) (W : List Nat) (C D E : Nat) (r : Request) :=
  allowed i r → Rate (Names.hp hi) C D E (assumptions W i r) (output W .bd i r)

theorem Rules.raise {hi : 1 ≤ i} {W : List Nat} {C D E K : Nat}
    (h : Rules hi W C D E r) (le : E ≤ K) : Rules hi W C D K r := by
  intro hr m g c q a f hq hf hc hs facts
  exact (h hr c hq hf hc hs facts).raise le

theorem rule (hi : 1 ≤ i) (r : Request) :
    ∃ xs : List Nat, ∀ W : List Nat, 0 ∉ W → (∀ j ∈ xs, j ≠ 0 → j ∈ W) →
      ∀ C D, ∃ E, Rules hi W C D E r := by
  by_cases hr : allowed i r
  · obtain ⟨xs,h⟩ := stable hi hr
    refine ⟨xs,?_⟩
    intro W hw cov C D
    obtain ⟨E,u⟩ := ((h W hw cov).fits (Names.hp hi)).emit C D
    exact ⟨E,fun _ => u⟩
  · exact ⟨[],fun _ _ _ _ _ => ⟨0,fun h => (hr h).elim⟩⟩

theorem library (hi : 1 ≤ i) (rs : List Request) :
    ∃ xs : List Nat, ∀ W : List Nat, 0 ∉ W → (∀ j ∈ xs, j ≠ 0 → j ∈ W) →
      ∀ C D, ∃ E, ∀ r ∈ rs, Rules hi W C D E r := by
  induction rs with
  | nil => exact ⟨[],fun _ _ _ _ _ => ⟨0,by simp⟩⟩
  | cons r rs ih =>
    obtain ⟨u,h⟩ := rule hi r
    obtain ⟨v,g⟩ := ih
    refine ⟨u ++ v,?_⟩
    intro W hw cov C D
    obtain ⟨n,hn⟩ := h W hw (fun j p => cov j (List.mem_append_left _ p)) C D
    obtain ⟨l,hl⟩ := g W hw (fun j p => cov j (List.mem_append_right _ p)) C D
    refine ⟨max n l,?_⟩
    intro a ha
    rcases List.mem_cons.mp ha with rfl|p
    · exact Rules.raise hn (Nat.le_max_left ..)
    · exact Rules.raise (hl _ p) (Nat.le_max_right ..)

end
end SIT.FragNode.Pass.Bd

import Bridge.DataRead
import SIT.SharpScript
import SIT.SharpSearch

/-!
# Verifying the certificate pass over the sorted rows

The induction invariant picks a cut in one fixed, counted proof word.
It asks only for the facts of the current row at its own right boundary.
At the next step, facts from all required shorter rows are transferred
to the current left boundary by monotonicity of the compaction counts.
-/
namespace SIT.Sharp.Recast.CertTape
variable [View]
open FragDef Semantics FragLengthGraph Slots Build
noncomputable section
variable {m : World} {p q out B : m.R.Word} {Γ Δ : Ctx m.D}
    {σ : Val m.D} {x : Γ.X} {d k : Nat} {W : List Nat} {u : Data p d W}
    {T : m.D → m.D → Padded.Script m} {F : m.R.Word → m.R.Word → Prop}
    {C tok : m.D → m.D → Prop} {keep : m.D → Prop} {i a s t : m.D}

def FactDef (p : m.R.Word) (d : Nat) (Γ : Ctx m.D) (F : m.R.Word → m.R.Word → Prop) :=
  ∀ {Δ : Ctx m.D} {r : Δ.X → Γ.X}, Ext Δ Γ r → ∀ {a v : WFn m.h Δ},
    Counted m Δ a → Counted m Δ v → (∀ y, Mark.retained lengthF p d (a y)) →
      Pred m.O Δ (fun y => F (a y) (v y))

def Stable (F : m.R.Word → m.R.Word → Prop) :=
  ∀ {B q v}, Pref q v → F B q → F B v

def Step (u : Data p d W) (k : Nat) (T : m.D → m.D → Padded.Script m)
    (F : m.R.Word → m.R.Word → Prop) :=
  ∀ {i s t B}, slots p d i B → At p d u.z u.t i (m.h.size B) s t →
    ∀ {n keep tok C out}, Compacted m n keep tok C out →
      (∀ {j l v}, T s t j l v → Padded.Slot m n keep tok j l v) →
      ∀ {Γ : Ctx m.D} {σ x}, Γ.sat σ x → u.Readers Γ → Counted m Γ (fun _ => out) →
      RuleDef m.O Γ (fun _ => C) →
      ∀ q, Pref q out → C (m.O.mul (m.R.emb k) s) (m.h.size q) → ValidPrefix q →
      (∀ A, Mark.retained lengthF p d A → m.R.LT (m.h.size A) (m.h.size B) → F A q) →
      Checkpoint out (fun v => C (m.O.mul (m.R.emb k) (m.O.succ t)) (m.h.size v) ∧
        (Mark.retained lengthF p d B → F B v))

omit [View] in
theorem FactDef.lift (hf : FactDef p d Γ F) {r : Δ.X → Γ.X} (e : Ext Δ Γ r) :
    FactDef p d Δ F :=
  fun {_ _} g {_ _} => hf (e.comp g)

private def Done (p : m.R.Word) (d k : Nat) (F : m.R.Word → m.R.Word → Prop)
    (out : m.R.Word) (C : m.D → m.D → Prop) (i _ _ t : m.D) :=
  ∃ B, slots p d i B ∧ Checkpoint out (fun v =>
    C (m.O.mul (m.R.emb k) (m.O.succ t)) (m.h.size v) ∧
      (Mark.retained lengthF p d B → F B v))

omit [View] in
private theorem done_def (k : Nat) (hp : Counted m Γ (fun _ => p))
    (hq : Counted m Γ (fun _ => out)) (hc : RuleDef m.O Γ (fun _ => C))
    (hf : FactDef p d Γ F) : QuadDef m.O Γ (fun _ => Done p d k F out C) := by
  intro Δ r e i a s t hi _ _ ht
  refine ((hp.lift e).factor (P:=fun y B => slots p d (i y) B ∧ Checkpoint out (fun v =>
    C (m.O.mul (m.R.emb k) (m.O.succ (t y))) (m.h.size v) ∧
      (Mark.retained lengthF p d B → F B v))) ?_).congr ?_
  · intro Θ g h B hb
    let l := e.comp h
    apply (slots_def d (hp.lift l) (hi.lift h) hb.toWordDef).and
    apply Counted.checkpoint (hq.lift l)
    intro Ξ w b v hv
    let j := l.comp b
    apply (hc j ((Num.emb m.h Ξ k).mul (ht.succ.lift (h.comp b))) hv.size).and
    have test := Mark.retained_def lengthF d (hp.lift j) (hb.toWordDef.lift b)
    let g := Ξ.subExt (fun y => Mark.retained lengthF p d (B (w y)))
    exact (test.guard (Q:=fun y => ¬ F (B (w y)) (v y)) ((hf (j.comp g) (hb.lift (b.comp g)) (hv.lift g)
      (fun y => y.property)).neg)).neg.congr (by simp)
  · intro y
    constructor
    · rintro ⟨B,_,key,v⟩
      exact ⟨B,key,v⟩
    · rintro ⟨B,key,v⟩
      exact ⟨B,Mark.base_inside ((represented (d:=order d) (q:=p) (b:=B)).mp ⟨_,key⟩),key,v⟩

omit [View] in
private theorem Done.checkpoint (key : slots p d i B)
    (h : Done p d k F out C i a s t) :
    Checkpoint out (fun v => C (m.O.mul (m.R.emb k) (m.O.succ t)) (m.h.size v) ∧
        (Mark.retained lengthF p d B → F B v)) := by
  obtain ⟨_,k',v⟩ := h
  cases Key.single key k'
  exact v

omit [View] in
private theorem transfer {j r : m.D} {v : m.R.Word}
    (c : Compacted m (m.O.mul (m.R.emb k) (m.O.succ (cells p d))) keep tok C out)
    (mono : Stable F) (hq : Pref q out) (hv : Pref v out)
    (h : m.O.le j r) (le : m.O.le r (m.O.succ (cells p d)))
    (cj : C (m.O.mul (m.R.emb k) j) (m.h.size q))
    (cr : C (m.O.mul (m.R.emb k) r) (m.h.size v)) (f : F B q) : F B v := by
  have bound := c.rank.mono (mul_l m.h _ h) (mul_l m.h _ le) cj cr
  obtain ⟨w,rfl⟩ := hv
  exact mono (hq.restrict ((size_le ..).mp bound)) f

private theorem pass (u : Data p d W) (k : Nat)
    (hx : Γ.sat σ x) (hr : u.Readers Γ) (hq : Counted m Γ (fun _ => out))
    (hc : RuleDef m.O Γ (fun _ => C)) (hf : FactDef p d Γ F) (mono : Stable F)
    (c : Compacted m (m.O.mul (m.R.emb k) (m.O.succ (cells p d))) keep tok C out)
    (copy : ∀ {i a s t}, At p d u.z u.t i a s t →
      ∀ {j l v}, T s t j l v → Padded.Slot m (m.O.mul (m.R.emb k)
        (m.O.succ (cells p d))) keep tok j l v)
    (step : Step u k T F) :
    ∀ i a s t, At p d u.z u.t i a s t → Done p d k F out C i a s t := by
  refine Queue.slotInductOn m.h (sep:=fun _ => m.R.emb 16) (n:=fun _ => cells p d)
    (K:=fun _ => lengths m (slots p d)) (L:=fun _ => letters m (slots p d))
    (W:=fun _ => scan m (cells p d) u.t u.z) (V:=fun _ => Done p d k F out C)
    hx hr.z u.sorted (fun {_ _} e {_ _ _ _} hi ha hs hj =>
      (hr.atSlot e hi ha hs hj).imp (done_def k hr.input hq hc hf e hi ha hs hj)) ?_
  intro i a s t slot ih
  obtain ⟨B,key,rfl⟩ := slot.1
  have before : m.O.le s (m.O.succ (cells p d)) :=
    m.R.trans slot.2.2.1.1 (m.R.le_of_lt slot.2.1)
  have start : Checkpoint out (fun q => C (m.O.mul (m.R.emb k) s) (m.h.size q)) := by
    rcases slot.2.2.1.2.1 with h|⟨j,_,e,w⟩
    · refine ⟨_,Weight.pref_empty _,m.stream.good_empty,?_⟩
      change C _ (m.h.size m.stream.empty)
      rw [h,m.h.discrete.mul_zero,size_empty,m.h.emb_zero]
      exact c.rank.zero
    · have prior : ¬ m.O.le s j := e ▸ m.h.discrete.succ_gt _
      have lt : m.R.LT j (m.O.succ (cells p d)) := m.R.lt_of_lt_of_le prior before
      obtain ⟨j',a',s',b,r⟩ := u.sorted.valid _ lt w
      obtain ⟨_,_,q,pref,ok,cq,_⟩ := ih j' a' s' j ⟨b,lt,r⟩ prior
      exact ⟨q,pref,ok,e ▸ cq⟩
  obtain ⟨q,pref,ok,st⟩ := start
  refine ⟨B,key,step key slot c (copy slot) hx hr hq hc q pref st ok ?_⟩
  intro A retained lt
  obtain ⟨j,key'⟩ := Slots.retained retained
  obtain ⟨s',t',_,prior,done⟩ := Queue.Earlier.shorter m.h u.sorted slot ih
    (show lengths m (slots p d) j (m.h.size A) from ⟨A,key',rfl⟩) lt
  obtain ⟨v,pv,_,cv,fv⟩ := done.checkpoint key'
  exact transfer c mono pv pref (m.h.discrete.discrete prior) before cv st (fv retained)

/-- The tape can have unused space at its end. Take the proof cut after
the last actual separator, using greatest search in the first tape. -/
theorem verify (u : Data p d W) (k : Nat)
    (hx : Γ.sat σ x) (hr : u.Readers Γ) (hq : Counted m Γ (fun _ => out))
    (hc : RuleDef m.O Γ (fun _ => C)) (hf : FactDef p d Γ F) (mono : Stable F)
    (c : Compacted m (m.O.mul (m.R.emb k) (m.O.succ (cells p d))) keep tok C out)
    (copy : ∀ {i a s t}, At p d u.z u.t i a s t →
      ∀ {j l v}, T s t j l v → Padded.Slot m (m.O.mul (m.R.emb k)
        (m.O.succ (cells p d))) keep tok j l v)
    (step : Step u k T F) :
    Checkpoint out (fun v => ∀ A, Mark.retained lengthF p d A → F A v) := by
  let P := fun t => scan m (cells p d) u.t u.z t (m.R.emb 16)
  have defn : Pred m.O Γ.push (fun y => P y.2) :=
    scan_def d hr.input hr.z hr.t Γ.ext (Num.last m.O Γ) (Num.emb m.h Γ.push 16)
  have all := pass u k hx hr hq hc hf mono c copy step
  by_cases yes : ∃ t, m.O.le t (cells p d) ∧ P t
  · have upper := m.h.discrete.trans (le_add m.h (cells p d) m.O.one) u.sorted.small
    obtain ⟨t,lt,sep,top⟩ := greatest m.h (F:=fun _ => P) hx defn upper yes
    have st : m.R.LT t (m.O.succ (cells p d)) :=
      fun bad => m.h.discrete.succ_gt _ (m.h.discrete.trans bad lt)
    obtain ⟨i,a,s,key,r⟩ := u.sorted.valid t st sep
    obtain ⟨_,_,q,pref,ok,rank,_⟩ := all i a s t ⟨key,st,r⟩
    refine ⟨q,pref,ok,?_⟩
    intro A ha
    obtain ⟨j,hj⟩ := Slots.retained ha
    obtain ⟨l,b,slot⟩ := u.sorted.slot
      (show lengths m (slots p d) j (m.h.size A) from ⟨A,hj,rfl⟩)
    have le : m.O.le b t := Classical.byContradiction (fun bad =>
      top b (le_not_succ m.h slot.2.1) bad slot.2.2.2.1)
    obtain ⟨v,pv,_,cv,fv⟩ := (all _ _ _ _ slot).checkpoint hj
    exact transfer c mono pv pref (add_r m.h le _) (m.h.discrete.discrete st) cv rank (fv ha)
  · refine ⟨m.stream.empty,Weight.pref_empty _,m.stream.good_empty,?_⟩
    intro A ha
    obtain ⟨j,hj⟩ := Slots.retained ha
    obtain ⟨l,b,slot⟩ := u.sorted.slot
      (show lengths m (slots p d) j (m.h.size A) from ⟨A,hj,rfl⟩)
    exact (yes ⟨b,le_not_succ m.h slot.2.1,slot.2.2.2.1⟩).elim

end
end SIT.Sharp.Recast.CertTape

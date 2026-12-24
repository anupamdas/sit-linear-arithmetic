import Bridge.BuildForm
import Bridge.DataRead
import SIT.SharpCellCompact

/-! # Sharp verification of the stored formula words

We compact the description tape and count symbols once in this ordinary
word. Each occupied cell interval cuts out a factor. The invariant for
the slot induction tests formation only on factors of that counted word.
-/
namespace SIT.Sharp.Recast.Build.Data
variable [View]
open FragDef Semantics Slots
open Recast.Names (Valid wrappedWord)
noncomputable section
variable {m : World} {Γ : Ctx m.D} {p a b q : m.R.Word} {W : List Nat}
  {d : Nat} {σ : Val m.D} {x : Γ.X} {C : m.D → m.D → Prop} (u : Data p d W)

private theorem rate_pos (W : List Nat) : 0 < rate W := by
  have pos (A : Fm) : 0 < A.len := by cases A <;> simp [Form.len,Atom.len] <;> omega
  exact Nat.lt_of_lt_of_le (pos (Node.layout W).fallback)
    (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))

private theorem not_empty : m.O.len u.Z ≠ m.O.zero := by
  have h := u.space
  rw [← m.h.mul_eq] at h
  intro e
  rw [e,← m.h.emb_zero] at h
  exact m.R.mul_ne_zero (fun h => (Nat.ne_of_gt (rate_pos W)) (m.R.inj h))
    (by rw [m.h.emb_zero]; exact m.h.discrete.succ_ne_zero _) (m.R.antisymm h (m.R.least _))

private abbrev slotWord (s a : m.D) := Here p d u.Z (m.R.emb (rate W)) u.w s a
private abbrev compact := CellCompact m u.Z (m.R.emb 16)
  (m.O.mul (m.R.emb (rate W)) (m.O.succ (cells p d))) u.w

private def check (q : m.R.Word) (_ a s _ : m.D) :=
  ∀ v, Inside v q → u.slotWord s a v → Valid v

private theorem check_def (h : u.Readers Γ) (hq : Counted m Γ (fun _ => q)) :
    QuadDef m.O Γ (fun _ => u.check q) := by
  intro Δ _ e i a s j _ ha hs _
  unfold check
  apply (hq.lift e).allInside
  intro Θ _ f v hv
  have g := e.comp f
  have hc := Num.emb m.h Θ (rate W)
  have hn := hc.mul ((cells_def d h.input).succ.lift g)
  exact (CellWord.defn (h.Z.lift g) (Num.emb m.h Θ 16) hn (h.w.lift g)
    (hc.mul (hs.lift f)) (hc.mul (ha.lift f).succ) hv.toWordDef).imp
      (hv.form.and hv.toWordDef.clean)

private theorem part {i a s t : m.D} (c : u.compact C q)
    (slot : At p d u.z u.t i a s t) (v : u.slotWord s a b) : Inside b q := by
  obtain ⟨_,_,⟨l,r,eq,_⟩,_⟩ := slot.compact c v
  exact ⟨l,r,eq⟩

private theorem counted (hx : Γ.sat σ x) (h : u.Readers Γ)
    (c : u.compact C q) (hq : Counted m Γ (fun _ => q)) (v : u.get a b) : Valid b := by
  have all : ∀ i a s t, At p d u.z u.t i a s t → u.check q i a s t := by
    refine Queue.slotInductOn m.h (sep:=fun _ => m.R.emb 16) (n:=fun _ => cells p d)
      (K:=fun _ => lengths m (slots p d)) (L:=fun _ => letters m (slots p d))
      (W:=fun _ => scan m (cells p d) u.t u.z) (V:=fun _ => u.check q)
      hx h.z u.sorted (fun {_ _} e {_ _ _ _} hi ha hs hj =>
        (h.atSlot e hi ha hs hj).imp (u.check_def h hq e hi ha hs hj)) ?_
    intro i a s t slot ih b _ hb
    obtain ⟨v,hv,⟨A,_,eq,hbody⟩,_⟩ := u.filled i a s t slot
    cases hb.unique hv
    refine (body.wrapped (fun _ _ => Recast.Names.Graph.valid u.names) ?_ hbody).valid
    intro x y lt get
    obtain ⟨j,_,_,s',_,t',_,slot',word⟩ := get
    rw [eq] at lt
    have before := u.sorted.earlier m.h slot.2.1 slot'.2.1 slot.1 slot.2.2 slot'.1 slot'.2.2 lt
    exact ih j _ _ _ slot' before y (u.part c slot' word) word
  obtain ⟨i,_,_,s,_,t,_,slot,word⟩ := v
  exact all i _ s t slot b (u.part c slot word) word

theorem valid (v : u.get a b) : Valid b := by
  let S := base m.D
  have hx : S.sat (fun _ => m.O.zero) () := trivial
  apply u.withReaders hx
  intro Δ _ _ τ y hy _ h
  have hn := (Num.emb m.h Δ (rate W)).mul ((cells_def d h.input).succ)
  apply withCellCompacted (m:=m) hy h.Z (Num.emb m.h Δ 16) hn h.w u.space u.not_empty
  intro Θ _ e _ _ hz _ q C _ _ c
  apply Counted.withWord (m:=m) hz q
  intro Ξ _ f _ _ hs hq
  exact u.counted hs (h.lift (e.comp f)) c hq v

theorem unwrap (v : u.get a b) : ∃ y, b = wrappedWord W y ∧ Valid y :=
  body.wrapped (fun _ _ => Recast.Names.Graph.valid u.names)
    (fun _ _ _ g => u.valid g) (u.equation v)

end
end SIT.Sharp.Recast.Build.Data

import Bridge.CertStep
import Bridge.EachRow

/-! # Allocating one name batch and one local derivation per retained record -/
namespace SIT.Sharp.Recast.Replay
variable [View]
open FragDef Semantics FragLengthGraph Slots CertTape
noncomputable section
variable {m : World} {p B : m.R.Word} {W : List Nat} {d i : Nat}
  {u : Build.Data p d W} {c : Axiom.Collection W} {Γ : Ctx m.D}
  {S : Build.Map m}

private def lastBand (S : Build.Map m) (B : m.R.Word) (a b : m.D) : Padded.Script m :=
  fun i j v => i = a ∧ j = b ∧ S B v

private theorem last_read (h : Print u i S) (hr : u.Readers Γ) {B : WFn m.h Γ} {a b : Fn Γ}
    (hB : Counted m Γ B) (ha : Num m.O Γ a) (hb : Num m.O Γ b) :
    Padded.Dynamic m Γ (fun y => lastBand S (B y) (a y) (b y)) := by
  intro Δ r e F hF
  refine (h.defn (hr.lift e) (hB.lift e) (F := fun y v => F y (a (r y)) (b (r y)) v) ?_).congr ?_
  · intro Θ _ j _ hv
    exact hF j (ha.lift (e.comp j)) (hb.lift (e.comp j)) hv
  · intro y
    exact ⟨fun ⟨v,s,f⟩ => ⟨_,_,v,⟨rfl,rfl,s⟩,f⟩,fun ⟨_,_,v,⟨rfl,rfl,s⟩,f⟩ => ⟨v,s,f⟩⟩

private theorem last_room (h : Print u i S) (hb : Mark.retained lengthF p d B) {a b : m.D}
    (eq : m.O.add a (Padded.width i B) = b) : Padded.Band m a b (lastBand S B a b) := by
  obtain ⟨w,hw⟩ := h.existsWord hb
  have e : lastBand S B a b = Padded.one m a b w := by
    funext k l v
    apply propext
    exact ⟨fun ⟨x,y,z⟩ => ⟨x,y,h.single z hw⟩,fun ⟨x,y,rfl⟩ => ⟨x,y,hw⟩⟩
  rw [e,← eq]
  exact Padded.Band.one (add_l m.h a (h.bound hw))

private def branch (P : Prop) (L R : Padded.Script m) : Padded.Script m :=
  fun i j v => (P ∧ L i j v) ∨ (¬P ∧ R i j v)

omit [View] in
private theorem branch_read {P : Γ.X → Prop} {L R : Γ.X → Padded.Script m}
    (hp : Pred m.O Γ P) (hl : Padded.Dynamic m Γ L) (hr : Padded.Dynamic m Γ R) :
    Padded.Dynamic m Γ (fun y => branch (P y) (L y) (R y)) := by
  intro Δ r e F hF
  refine (((hp.lift e).and (hl e (F := F) hF)).or
    ((hp.lift e).neg.and (hr e (F := F) hF))).congr ?_
  intro y
  constructor
  · rintro (⟨h,i,j,v,b,f⟩|⟨h,i,j,v,b,f⟩)
    · exact ⟨i,j,v,Or.inl ⟨h,b⟩,f⟩
    · exact ⟨i,j,v,Or.inr ⟨h,b⟩,f⟩
  · rintro ⟨i,j,v,⟨h,b⟩|⟨h,b⟩,f⟩
    · exact Or.inl ⟨h,i,j,v,b,f⟩
    · exact Or.inr ⟨h,i,j,v,b,f⟩

def row (g : Names.Programs W) (u : Build.Data p d W) (c : Axiom.Collection W)
    (i : Nat) (S : Build.Map m) : KeyScript m := fun B s t =>
  let k := g.batchRate (queries c).length + i
  let a := m.O.mul (m.R.emb k) s
  let b := m.O.mul (m.R.emb k) (m.O.succ t)
  branch (Mark.retained lengthF p d B)
    (Padded.union (Names.batch g u (queries c) (ask u B) a (m.h.size B))
      (lastBand S B (Names.stop g m (queries c).length a (m.h.size B)) b))
    (Padded.one m a b m.stream.empty)

theorem row_read (g : Names.Programs W) (c : Axiom.Collection W) (h : Print u i S)
    (hr : u.Readers Γ) {B : WFn m.h Γ} {s t : Fn Γ}
    (hB : Counted m Γ B) (hs : Num m.O Γ s) (ht : Num m.O Γ t) :
    Padded.Dynamic m Γ (fun y => row g u c i S (B y) (s y) (t y)) := by
  let k := g.batchRate (queries c).length + i
  have ha := (Num.emb m.h Γ k).mul hs
  have hb := (Num.emb m.h Γ k).mul ht.succ
  dsimp only [row]
  apply branch_read (Mark.retained_def lengthF d hr.input hB.toWordDef)
  · apply Padded.Dynamic.join
    · exact Names.batch_read (H := fun y => ask u (B y)) g hr (queries c) ha hB.size
        (fun j _ => read hr hB j)
    · exact last_read h hr hB (Names.stop.num g (queries c).length ha hB.size) hb
  · exact Padded.Dynamic.one ha hb (WordDef.empty m Γ)

theorem row_room (g : Names.Programs W) (c : Axiom.Collection W) (h : Print u i S)
    (B : m.R.Word) (s t j : m.D) (_ : slots p d j B)
    (slot : Build.At p d u.z u.t j (m.h.size B) s t) :
    let k := g.batchRate (queries c).length + i
    Padded.Band m (m.O.mul (m.R.emb k) s) (m.O.mul (m.R.emb k) (m.O.succ t))
      (row g u c i S B s t) := by
  dsimp only [row]
  have et : m.O.add s (m.h.size B) = t := slot.2.2.2.2.1
  by_cases hb : Mark.retained lengthF p d B
  · have eq (L R : Padded.Script m) : branch (Mark.retained lengthF p d B) L R = L := by
      funext a b v
      simp [branch,hb]
    rw [eq]
    have le := m.R.trans (Slots.size_le_of_occurs (Mark.retained_inside hb)) (size_bound p)
    apply Padded.Band.join (Names.batch_band g u (queries c) _ le (fun j hj => asked u B j hj))
    apply last_room h hb
    rw [← et,Functional.Ops.succ,m.h.discrete.add_assoc,m.h.discrete.mul_add,Names.stop,
      m.h.discrete.add_assoc,Padded.width]
    congr 1
    rw [← m.h.mul_eq (m.R.emb (_ + _)),← m.R.add_emb,m.R.add_mul,m.h.mul_eq,m.h.mul_eq,m.h.add_eq]
    rfl
  · have eq (L R : Padded.Script m) : branch (Mark.retained lengthF p d B) L R = R := by
      funext a b v
      simp [branch,hb]
    rw [eq,← et]
    exact Padded.Band.empty (mul_l m.h _ (m.R.trans (le_add m.h ..) (le_add m.h ..)))

end
end SIT.Sharp.Recast.Replay

import Bridge.CertRun
import Bridge.ReplayRows

/-!
# Retaining extra certificates from the sorted pass

The same induction can remember additional sharp monotone facts for
each row. In particular, certificates from a name comparison may be
read later at generalization and axiom lines.
-/
namespace SIT.Sharp.Recast.CertTape
variable [View]
open FragDef Semantics FragLengthGraph Slots Build
noncomputable section
variable {m : World} {p : m.R.Word} {Γ : Ctx m.D} {σ : Val m.D} {x : Γ.X}
    {d k : Nat} {W : List Nat} {T : Rows m}

variable {F : m.R.Word → m.R.Word → Prop}

def More (u : Data p d W) (F : m.R.Word → m.R.Word → Prop) (B q : m.R.Word) :=
  Facts u B q ∧ F B q

theorem moreDef (u : Data p d W) (hr : u.Readers Γ) (hf : FactDef p d Γ F) :
    FactDef p d Γ (More u F) := by
  intro Δ r e a v ha hv h
  exact (factDef u hr.get e ha hv h).and (hf e ha hv h)

theorem moreStable (u : Data p d W) (hf : Stable F) : Stable (More u F) :=
  fun {_ _ _} e h => ⟨stable u e h.1,hf e h.2⟩

theorem withNames (u : Data p d W) (hx : Γ.sat σ x) (hr : u.Readers Γ)
    (hf : FactDef p d Γ F) (mono : Stable F)
    (r : Reader u Γ T) (h : Room u k T) (step : Step u k T (More u F)) :
    ∃ q, ValidPrefix q ∧ (∀ A, Mark.retained lengthF p d A → More u F A q) ∧
      m.O.le (m.h.size q) (m.O.mul (m.R.emb (cost d k)) (m.O.len p.code)) := by
  let n := m.O.mul (m.R.emb k) (m.O.succ (cells p d))
  let z := FragModal.power m.R (m.R.addFn p.code (m.R.emb 2)) (2*cost d k)
  have bd : m.O.le n (m.O.mul (m.R.emb (cost d k)) (m.O.len p.code)) := by
    rw [cost,← m.R.mul_emb,m.h.mul_eq,m.h.discrete.mul_assoc]
    exact mul_l m.h _ (bound p d).1
  have cap := capacity m.h p.code (cost d k)
  have le : m.O.le n (m.O.len z) :=
    m.R.trans bd (m.R.trans (le_add m.h _ _) cap)
  have nz : m.O.len z ≠ m.O.zero := fun e => succ_not_le m.h cap
    (show m.O.le (m.O.len z) _ by rw [e]; exact m.h.discrete.least _)
  have hn : Num m.O Γ (fun _ => n) :=
    (Num.emb m.h Γ k).mul (cells_def d hr.input).succ
  let e := Γ.addExt z
  apply Padded.withScript (m:=m) (Ctx.addSat hx z) (Num.param Γ m.O z) (hn.lift e)
    (reader (hr.lift e) (r.lift e)) (layout h) le nz
  intro Δ _ g _ _ hy _ out C _ hc c copy
  apply Counted.withWord (m:=m) hy out
  intro Θ _ l _ _ hv hq
  have read := hr.lift (e.comp (g.comp l))
  obtain ⟨q,pref,ok,facts⟩ := verify u k hv read hq (hc.lift l)
    (moreDef u read (FactDef.lift hf (e.comp (g.comp l)))) (moreStable u mono) c
    (fun {_ _ _ _} atSlot {_ _ _} v => copy ⟨_,_,_,_,atSlot,v⟩) step
  exact ⟨q,ok,facts,m.R.trans ((size_le ..).mpr pref.le) (m.R.trans c.length bd)⟩

end
end SIT.Sharp.Recast.CertTape

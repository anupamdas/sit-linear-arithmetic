import Bridge.CertBand

/-!
# Complete certificate and name pass

Compile the local proof blocks for all retained words in the sorted
queue. The multiplier depends only on the fixed programs and depth.
-/
namespace SIT.Sharp.Recast.Replay
variable [View]
open FragDef Semantics FragLengthGraph Slots CertTape
noncomputable section
variable {m : World} {p : m.R.Word} {W : List Nat} {d i : Nat}
  {u : Build.Data p d W} {c : Axiom.Collection W} {S : Build.Map m}

theorem row_covers (g : Names.Programs W) (u : Build.Data p d W) (c : Axiom.Collection W)
    (i : Nat) (S : Build.Map m) :
    Covers g u c S (g.batchRate (queries c).length + i) (eachRow u (row g u c i S)) := by
  constructor
  · intro j s t B key atSlot discard
    rw [eachRow_eq u _ key atSlot]
    exact Or.inr ⟨discard,rfl,rfl,rfl⟩
  · intro j s t B key atSlot hb a b w hw
    rw [eachRow_eq u _ key atSlot]
    exact Or.inl ⟨hb,Or.inl hw⟩
  · intro j s t B key atSlot hb w hw
    rw [eachRow_eq u _ key atSlot]
    exact Or.inl ⟨hb,Or.inr ⟨rfl,rfl,hw⟩⟩

theorem certify_all (g : Names.Programs W) (h : Print u i S) (ok : Delivers u c S) :
    ∃ q, ValidPrefix q ∧ Done u c q ∧
      m.O.le (m.h.size q)
        (m.O.mul (m.R.emb (CertTape.cost d (g.batchRate (queries c).length + i))) (m.O.len p.code)) := by
  apply u.withReaders (Ctx.start m.O)
  intro Γ _ _ σ x hx _ hr
  apply certify hx hr _ _ h ok (row_covers g u c i S)
  · apply eachRow_reader hr
    intro Δ rd B s t hB hs ht
    exact row_read g c h rd hB hs ht
  · exact eachRow_room u _ _ (row_room g c h)

end
end SIT.Sharp.Recast.Replay

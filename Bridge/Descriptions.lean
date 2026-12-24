import Bridge.DescriptionData
import Bridge.BuildPrior
import Bridge.Make

/-!
# Constructing the actual two tapes for any accepted proof in a zero-level model

The output of this module consists of unshared literal unary formula
descriptions. Object-language certificates about these formulas are a
separate proof-printing problem.
-/
namespace SIT.Sharp.Recast.Build
variable [View]
open FragDef FragLengthGraph Slots Semantics
open FragNode (Layout)
noncomputable section

variable {m : World} {p : m.R.Word} {d : Nat} {z t Z : m.D} {C : Nat}
  {Γ : Ctx m.D} {x : Γ.X} {σ : Val m.D}

omit [View] in
theorem place (tape : Tape p d z t) (pad : m.O.le (m.R.emb 16) (m.O.len z)) (r : Nat) :
    ∃ Z, m.O.le (m.R.emb 16) (m.O.len Z) ∧
      m.O.le (m.O.mul (m.R.emb r) (m.O.succ (cells p d))) (m.O.len Z) := by
  obtain ⟨Z,e⟩ := Budget.exact_pad m.h z (r+1)
  rw [← m.R.add_emb,← m.h.mul_eq,m.R.add_mul,m.R.one_mul] at e
  refine ⟨Z,?_,?_⟩
  · rw [e]
    exact m.R.trans pad (m.R.le_add_left ..)
  · rw [e,m.h.mul_eq]
    exact m.R.trans (mul_l m.h _ tape.small) (m.R.le_add_right ..)

omit [View] in
theorem fill (L : Layout) (N : Map m)
    (hx : Γ.sat σ x) (hp : Counted m Γ (fun _ => p))
    (hz : Num m.O Γ (fun _ => z)) (ht : Num m.O Γ (fun _ => t))
    (hZ : Num m.O Γ (fun _ => Z)) (hN : Binds m Γ (fun _ => N))
    (tape : Tape p d z t) (g : Good p) (func : Functional N) (names : Names N C p)
    (pad : m.O.le (m.R.emb 16) (m.O.len Z))
    (small : m.O.le (m.O.mul (m.R.emb (L.cost C)) (m.O.succ (cells p d))) (m.O.len Z)) :
    let c := m.R.emb (L.cost C)
    ∃ w, m.O.le (m.O.len w) (m.O.mul (m.O.mul c (m.O.succ (cells p d))) (m.R.emb 5)) ∧
      Filled L N p d z t Z c w := by
  intro c
  have hc := Num.emb m.h Γ (L.cost C)
  have hs := Num.emb m.h Γ 16
  obtain ⟨v,e⟩ := Budget.exact_pad m.h Z 5
  have cap : m.O.le (m.O.mul (m.O.mul c (m.O.succ (cells p d))) (m.O.len (m.R.emb 16))) (m.O.len v) := by
    rw [width,e,m.h.discrete.mul_comm]
    exact mul_l m.h _ small
  obtain ⟨w,bd,endp⟩ := Queue.buildTape (m := m) (Γ := Γ)
    (z := fun _ => z) (Z := fun _ => Z) (c := fun _ => c)
    (sep := fun _ => m.R.emb 16) (n := fun _ => cells p d) (u := fun _ => m.R.emb 16) (K := fun _ => lengths m (slots p d))
    (L := fun _ => letters m (slots p d)) (W := fun _ => scan m (cells p d) t z)
    (F := fun _ => make L N p d z t Z c) (ok := fun _ => ok L N p d z t Z c)
    hx hz hs (cells_def d hp) (lengths_def (paths m d) hp) (letters_def (paths m d) hp)
    (scan_def d hp hz ht) hZ hs hc (make_def (N:=fun _ : Γ.X => N) L d hN hp hz ht hZ hc)
    (ok_def (N:=fun _ : Γ.X => N) L d hN hp hz ht hZ hc) tape small cap pad (m.R.refl _) (prior L N Z c tape)
    (literal L N Z c tape) (constructible (C:=C) (N:=N) L Z tape g func names)
  refine ⟨w,?_,endp⟩
  change m.O.le (m.O.len w) (m.O.mul _ (m.O.len (m.R.emb 16))) at bd
  rw [width] at bd
  exact bd

/-- No assumptions on lengths, multiplicities, or complexity of the input
lines. Only their ordinary validity is used. -/
theorem descriptions (g : Good p) (d : Nat) (W : List Nat) : Nonempty (Data p d W) := by
  obtain ⟨z,t,ez,bd,tape⟩ := Slots.tape p d
  have pad : m.O.le (m.R.emb 16) (m.O.len z) := by rw [ez]; exact (bound p d).2
  obtain ⟨Z,hZ,cap⟩ := place tape pad (rate W)
  apply Counted.withWord (m := m) (Ctx.start m.O) p
  intro Γ _ _ _ _ hx hp
  apply Ctx.withNum (R := m.O) hx z
  intro Δ _ f _ _ hy _ hz
  apply Ctx.withNum (R := m.O) hy t
  intro Θ _ g' _ _ hi _ ht
  apply Ctx.withNum (R := m.O) hi Z
  intro Ξ _ k _ _ hj _ hcap
  apply Recast.Names.withGraph hj p W
  intro Ω _ l _ _ hv _ u b r _ _ _ shape fit hN func names
  let N := Recast.Names.Graph W m u b r
  let e := k.comp l
  let e' := g'.comp e
  obtain ⟨w,len,complete⟩ := fill (C := (Recast.Names.layout W).rate) (Node.layout W) N hv
    (hp.lift (f.comp e')) (hz.lift e') (ht.lift e) (hcap.lift l) hN tape g func names hZ cap
  exact ⟨⟨z,t,Z,w,u,b,r,shape,fit,tape,cap,complete,bd,len⟩⟩

theorem for_accepted {a : m.R.Word} (h : m.stream.accept (Recast.labels m) p a)
    (d : Nat) (W : List Nat) : Nonempty (Data p d W) :=
  descriptions h.1 d W
end
end SIT.Sharp.Recast.Build

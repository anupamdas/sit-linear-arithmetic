import Bridge.AxiomProgram
import Bridge.AxiomProofs

/-!
# The actual axiom part of chronological replay

The list of programs is finite and independent of the input proof.
It includes the finitely many possible zero flags at named positions.
Their word arguments are obtained by sharp reads from the two tapes.
-/
namespace SIT.Sharp.Recast.Axiom
variable [View]
open FragDef FragModal
noncomputable section
variable {m : World} {p a q r : m.R.Word} {W : List Nat} {d : Nat}
  {L : List (Script W)} {b : Script W} {ρ f : Env m}
  {u : Build.Data p d W} {z : Term → Bool} {Γ : Ctx m.D}

abbrev Entry (W : List Nat) := (b : Script W) × Program b

def entries (c : Collection W) (hw : 0 ∉ W) : List (Entry W) :=
  c.scripts.flatMap fun b => (b.emit hw c.projections).choose.map (Sigma.mk b)

def Entry.charge (e : Entry W) := Model.cost e.2.rows * (rate W+1)

def Entry.outputs (u : Build.Data p d W) (e : Entry W) :=
  rows u e.1.scheme e.2.flag e.2.rows

def budget (c : Collection W) (hw : 0 ∉ W) :=
  ((entries c hw).map Entry.charge).sum

theorem is_script {c : Collection W} {hw : 0 ∉ W} {e : Entry W} (h : e ∈ entries c hw) :
    e.1 ∈ c.scripts := by
  obtain ⟨b,hb,g⟩ := List.mem_flatMap.mp h
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp g
  exact hb

theorem covers (c : Collection W) (hw : 0 ∉ W) (depth : 14 ≤ d)
    (u : Build.Data p d W) (seg : m.stream.segment p r a) (ax : Chronological.Axiom a) :
    (∃ A ∈ T0.axioms, a = m.R.word (Words.word A)) ∨
    ∃ i ∈ entries c hw, ∃ w, Entry.outputs u i r a w := by
  rcases c.all ax with fixed|⟨b,hb,ρ,chk,sep,rfl⟩
  · exact .inl fixed
  obtain ⟨σ,g⟩ := Hits.make b.good chk sep ⟨r,seg⟩
  obtain ⟨f,k,_⟩ := Args.make u b.good g depth ⟨r,seg⟩
  obtain ⟨pr,hpr,z⟩ := (b.emit hw c.projections).choose_spec
    (fun i => Names.truth (σ i = m.R.word [.v]))
  exact .inr ⟨⟨b,pr⟩,List.mem_flatMap.mpr ⟨b,hb,List.mem_map.mpr ⟨pr,hpr,rfl⟩⟩,
    _,σ,g,z,f,k,rfl⟩

theorem gives (c : Collection W) (hw : 0 ∉ W) (depth : 14 ≤ d)
    (h : Records u c.scripts q) {e : Entry W} (he : e ∈ entries c hw)
    (seg : m.stream.segment p r a) {v : m.R.Word} (w : Entry.outputs u e r a v) :
    Padded.Delivers q (fun _ => False) (u.lifted a) v := by
  obtain ⟨σ,g,z,f,k,rfl⟩ := w
  intro q' pref good _
  have b := k.sound e.1.good g depth ⟨r,seg⟩
  obtain ⟨n,x⟩ := (h.extend pref).premises (is_script he) ⟨r,seg⟩ g z b
  have eq := g.2.2.2.1
  have line : m.stream.member p (e.1.scheme.root.eval σ) := eq.symm ▸ (show m.stream.member p a from ⟨r,seg⟩)
  rw [← eq]
  exact e.2.works depth line g.2.1 b.1 b.2.2 good (h.extend pref).certified n x

theorem kit (c : Collection W) (hw : 0 ∉ W) (depth : 14 ≤ d) (fixed : Padded.fixedDepth ≤ d)
    (hr : u.Readers Γ) (h : Records u c.scripts q) :
    ∃ R, Padded.RowReader m Γ p R ∧ Padded.AxKit q u (budget c hw + Padded.fixedRate W) R := by
  refine Padded.with_fixed (entries c hw) (Entry.outputs u) (fun _ _ => reader hr)
    ?_ (fun e _ => unique e.1.good) (fun _ he {_ _ _} seg _ w => gives c hw depth h he seg w)
    (fun {_ _} seg ax => covers c hw depth u seg ax) hw fixed
  intro e he
  refine Padded.fits_mono (k := Entry.charge e) (U := Entry.outputs u e) ?_ (fit (u := u) (z := e.2.flag) (ds := e.2.rows) e.1.good depth)
  change Entry.charge e ≤ budget c hw
  have g (es : List (Entry W)) (h : e ∈ es) : Entry.charge e ≤ (es.map Entry.charge).sum := by
    induction es with
    | nil => contradiction
    | cons i is ih =>
      rw [List.map_cons,List.sum_cons]
      rcases List.mem_cons.mp h with rfl|h
      · exact Nat.le_add_right .. 
      exact Nat.le_trans (ih h) (Nat.le_add_left ..)
  exact g _ he

end
end SIT.Sharp.Recast.Axiom

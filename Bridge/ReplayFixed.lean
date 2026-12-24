import Bridge.ReplaySelect

/-!
# Lifted blocks for the finite list of base axioms

Every fixed axiom has an ordinary proof of its lift. Choosing these
standard proof strings before choosing a world gives a constant charge.
Only the ordinary table lookup at a fixed standard input is used.
-/
namespace SIT.Sharp.Recast.Padded
open Sharp.Padded
variable [View]
open FragModal Semantics Words FragDef Chronological Ordinary
noncomputable section
variable {m : World} {p b : m.R.Word} {Γ : Ctx m.D} {W : List Nat} {A : Fm}
    {d k : Nat} {u : Build.Data p d W}

theorem fixed_lift (hw : 0 ∉ W) (ha : A ∈ T0.axioms) :
    Source (UniformB.star checker (Node.desc W A)) := by
  have h : Source A.embed := ⟨[],by simp [Blocks.Only], FragCalc.Provable.ax (.basic A ha)⟩
  rw [Form.embed_empty] at h
  obtain ⟨ts,pr⟩ := fixed_proof h
  refine (equivalent (UniformB.star_wf checker (Node.desc_word hw A).1)).mpr ?_
  intro n σ v hv
  have e := ((Node.desc_word hw A).2 n (set σ 0 v)).mp hv
  exact (sat_provAt n _).mpr ⟨_,e.symm,_,pr n.J⟩

private def literal (W : List Nat) (A : Fm) : List Tok := by
  classical
  exact if h : 0 ∉ W ∧ A ∈ T0.axioms then
    Classical.choose (fixed_proof (fixed_lift h.1 h.2)) else []

private theorem literal_ok (hw : 0 ∉ W) (ha : A ∈ T0.axioms) (m : World) :
    m.stream.accept (L m) (m.R.word (literal W A))
      (Binary.lifted (m.R.word (word (Node.desc W A)))) := by
  classical
  rw [literal,dif_pos (And.intro hw ha),lift_literal]
  exact Classical.choose_spec (fixed_proof (fixed_lift hw ha)) m

def fixedDepth := (T0.axioms.map Form.len).sum
def fixedRate (W : List Nat) := (T0.axioms.map (fun A => (literal W A).length)).sum

omit [View] in
private theorem charge_le {L : List Fm} (f : Fm → Nat) (h : A ∈ L) :
    f A ≤ (L.map f).sum := by
  induction L with
  | nil => contradiction
  | cons B bs ih =>
    rw [List.map_cons,List.sum_cons]
    rcases List.mem_cons.mp h with rfl|h
    · exact Nat.le_add_right _ _
    exact Nat.le_trans (ih h) (Nat.le_add_left _ _)

def basic (m : World) (W : List Nat) (A : Fm) : Rows m := fun _ a w =>
  a = m.R.word (word A) ∧ w = m.R.word (literal W A)

theorem basic_reader (W : List Nat) (A : Fm) :
    RowReader m Γ p (basic m W A) := by
  intro Δ _ _ _ _ _ ha _ F hF
  have e : Ext Δ Δ id := ⟨Nat.le_refl _,fun h => h⟩
  refine ((ha.toWordDef.eq (WordDef.word m Δ (word A))).and
    (hF e (WordDef.word m Δ (literal W A)))).congr ?_
  exact fun _ => ⟨fun ⟨g,f⟩ => ⟨_,⟨g,rfl⟩,f⟩,fun ⟨_,⟨g,e⟩,f⟩ => ⟨g,e ▸ f⟩⟩

theorem basic_fits (W : List Nat) (ha : A ∈ T0.axioms) :
    Fits p (fixedRate W) (basic m W A) := by
  rintro r a _ w ⟨_,rfl⟩
  rw [size_word]
  have e : (literal W A).length ≤ fixedRate W := charge_le (fun B => (literal W B).length) ha
  have h := mul_l m.h (m.R.emb (fixedRate W))
    (m.h.discrete.one_le (m.h.discrete.succ_ne_zero (m.h.size a)))
  rw [m.h.discrete.mul_one] at h
  exact m.h.discrete.trans ((m.R.le ..).mpr e) h

theorem basic_gives (hw : 0 ∉ W) (ha : A ∈ T0.axioms) (depth : fixedDepth ≤ d)
    {r a w : m.R.Word} (seg : m.stream.segment p r a) (entry : basic m W A r a w) :
    Delivers b (fun _ => False) (u.lifted a) w := by
  obtain ⟨rfl,rfl⟩ := entry
  have bound : A.len ≤ d := Nat.le_trans (charge_le Form.len ha) depth
  have h := literal_ok hw ha m
  intro q _ good _
  change m.stream.accept _ _ (Binary.lifted (u.term _))
  rw [u.term_eq (u.get_standard A bound ⟨r,seg⟩)]
  have both := m.stream.good_cat (m.stream.ok_mono (L m)) good h.1
  obtain ⟨_,clean,v,hv,e⟩ := h
  refine ⟨both,clean,q ⋄ v,m.stream.break_cat good.1 hv,?_⟩
  unfold join
  rw [e]
  repeat rw [m.stream.assoc]

end
end SIT.Sharp.Recast.Padded

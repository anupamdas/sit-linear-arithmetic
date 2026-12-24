import SIT.FragCalcAtomEmit

/-! # Exact local discharge on a marked atomic row -/
namespace SIT.FragNode.Atomic
open FragScan FragScan.Grammar FragTable FragMatrixScan Pass Words FragPositive
noncomputable section
variable {m : Model} {d : Tok} {W : List Nat} {i K E : Nat} {t x y a b c : m.R.Word}

def Part (a b : m.R.Word) := m.M.le a.scale b.scale ∧ (Absent b → Absent a)

theorem Part.trans (h : Part a b) (k : Part b c) : Part a c :=
  ⟨m.R.trans h.1 k.1,fun p => h.2 (k.2 p)⟩

theorem parts (h : Ends a) (b : m.R.Word) : Part a (a ⋄ b) ∧ Part b (a ⋄ b) :=
  ⟨⟨FragWord.Word.left_le_cat_scale m.ind _ _,fun g => ((Absent.cat_iff h).mp g).1⟩,
    ⟨FragWord.Word.right_le_cat_scale m.ind _ _,fun g => ((Absent.cat_iff h).mp g).2⟩⟩

def place (a b c : m.R.Word) (j : J) := if j = 0 then a else if j = 1 then b else c

theorem read (hd : d ∈ tags)
    (n : (layout W).node (Names.graph W m) t (m.R.word [d] ⋄ x) y) :
    ∃ v z : J → m.R.Word, y = combine W d z ∧
      ∀ j, Names.graph W m (v j) (z j) ∧ Part (v j) (m.R.word [d] ⋄ x) := by
  have tag (u : m.R.Word) := (parts (Ends.token (m := m) (d := d)
    (by intro e; subst d; simp [tags] at hd)) u).2
  obtain ⟨u,rfl,p⟩ := Layout.node_tag n
  have h : slots d = [false] ∨ slots d = [false,false] ∨ slots d = [false,false,false] := by
    simp [tags] at hd
    rcases hd with rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  rcases h with h|h|h <;> rw [h] at p
  · obtain ⟨z,hz,rfl⟩ := Layout.parts_single p
    exact ⟨fun _ => x,fun _ => z,by rw [combine,h];rfl,fun _ => ⟨hz,tag x⟩⟩
  · obtain ⟨a,b,rfl,z,u,rfl,hz,q⟩ := p
    obtain ⟨w,hw,rfl⟩ := Layout.parts_single q
    have hv := parts (Ends.name (Names.graph_out (m := m) (v := a) (z := z) (W := W) hz).1) b
    refine ⟨place a b b,place z w w,by rw [combine,h];rfl,?_⟩
    intro j
    unfold place
    split
    · exact ⟨hz,hv.1.trans (tag _)⟩
    split <;> exact ⟨hw,hv.2.trans (tag _)⟩
  · obtain ⟨a,b,rfl,z,u,rfl,hz,q⟩ := p
    obtain ⟨b,c,rfl,w,u,rfl,hw,q⟩ := q
    obtain ⟨r,hr,rfl⟩ := Layout.parts_single q
    have hv := parts (Ends.name (Names.graph_out (m := m) (v := a) (z := z) (W := W) hz).1) (b ⋄ c)
    have hu := parts (Ends.name (Names.graph_out (m := m) (v := b) (z := w) (W := W) hw).1) c
    refine ⟨place a b c,place z w r,by rw [combine,h];rfl,?_⟩
    intro j
    unfold place
    split
    · exact ⟨hz,hv.1.trans (tag _)⟩
    split
    · exact ⟨hw,hu.1.trans (hv.2.trans (tag _))⟩
    · exact ⟨hr,hu.2.trans (hv.2.trans (tag _))⟩

variable {D : Type} {R : FragBuss.Ops D} {H : R.Models i} {hi : 1 ≤ i}
local notation "M" => words H hi
local notation "B" => Names.bundle H hi
local notation "P" => Names.hp hi

theorem discharge {q x y t : (M).R.Word}
    (typed : Names.Typed hi W K) (rate : Rates hi W K E (pairs i))
    (hd : d ∈ tags) (r : Request) (hr : r ∈ requests i)
    (n : (layout W).node (Names.graph W (M)) t ((M).R.word [d] ⋄ x) y)
    (need : needed i ((M).R.word [d] ⋄ x) r)
    (hq : FragModal.Replay.Good (m := B) P (table H hi) q) :
    FragModal.Replay.Emits (m := B) P (table H hi) E q ((M).R.word [d] ⋄ x) (cert i y r) := by
  obtain ⟨v,z,rfl,parts⟩ := read hd n
  have rate' : FragCalc.Stable.Rate (Names.hp hi) (Names.cost W) K E (assumptions W r) (output W d i r) := rate (d,r) (List.mem_flatMap.mpr ⟨d,hd,List.mem_map.mpr ⟨r,hr,rfl⟩⟩)
  have le : ∀ j, R.le (v j).scale (FragModal.Replay.weight (B) ((M).R.word [d] ⋄ x)) :=
    fun j => H.ring.trans (parts j).2.1 (H.ring.le_mul_of_pos_right _
      ((H.ring.lt_emb 0 16).mpr (by decide)))
  have hn : ∀ j, Names.named (flag r) (M) (v j) := by
    intro j
    have hv := (Names.graph_out (parts j).1).1
    refine ⟨hv,fun f => (Absent.name_iff hv).mp ((parts j).2.2 ?_)⟩
    cases r with
    | absent => exact need
    | matrix => exact need.2.2.1
    | _ => contradiction
  have u := emit (H := H) hd typed rate' hq (fun j => (parts j).1) le hn
  have e (a : (M).R.Word) :
      cert i a r = line (m := B) P (test i r) a := by
    simp only [cert,line,NodeCert.leaf,NodeCert.cert,Form.conj,Form.ex,Logic.atVar,
      fol,if_true,if_neg (by decide : 2 ≠ 0),FragModal.Model.print,FragModal.Model.print_embed,Form.eq]
    rfl
  rw [e]
  exact u


/-- A single output budget suffices for all local atomic certificates, in
    every model of the target fragment. Prefix and cost selection precede
    the choice of model, row and certificate. -/
theorem atomic_rows (hi : 1 ≤ i) :
    ∃ xs : List Nat, ∀ W, 0 ∉ W → (∀ j ∈ xs, j ≠ 0 → j ∈ W) →
      ∃ E, ∀ {D : Type} {R : FragBuss.Ops D} {H : R.Models i}
        {q x y t : (words H hi).R.Word} {d : Tok} {r : Request},
        d ∈ tags → r ∈ requests i →
        (layout W).node (Names.graph W (words H hi)) t ((words H hi).R.word [d] ⋄ x) y →
        needed i ((words H hi).R.word [d] ⋄ x) r → good i (m := words H hi) q →
        FragModal.Replay.Emits (m := Names.bundle H hi) (Names.hp hi)
          (table H hi) E q ((words H hi).R.word [d] ⋄ x) (cert i y r) := by
  obtain ⟨xs,f⟩ := library hi
  refine ⟨xs,?_⟩
  intro W hw cov
  obtain ⟨K,E,typed,rates⟩ := f W hw cov
  refine ⟨E,?_⟩
  intro D R H q x y t d r hd hr row need hq
  apply discharge typed rates hd r hr row need
  unfold good labels words at hq
  rw [FragU.Checker.labels_eq H hi FragU.cleanLength (length_meaning H hi)] at hq
  exact hq

end
end SIT.FragNode.Atomic

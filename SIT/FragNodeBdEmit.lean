import SIT.FragNodeBdProof
import SIT.FragCheckBinaryGives
import SIT.FragCalcAtomPrint

/-! # Printing the bounded quantifier certificate in an ordinary proof -/
namespace SIT.FragNode.Pass.Bd
open Form Semantics FragBuss FragCheck FragScan FragPositive
open FragTable (Model)
open FragScan.Grammar (tallies)
open Atomic (J F prev output combine)
open FragModal.Model (print)
open FragModal.Replay (Available Good Emits)
open FragName.Templates (wrap apartLine Separation)
noncomputable section

variable {i C E K L : Nat} {W : List Nat} {r : Request}
    {D : Type} {R : Ops D} {H : R.Models i} {hi : 1 ≤ i}
local notation "M" => words H hi
local notation "B" => Names.bundle H hi
local notation "hp" => Names.hp hi

theorem emit {z : J → H.ring.Word} {q a : H.ring.Word}
    (hr : allowed i r) (rate : Rules hi W C K E r)
    (hq : Good (m := B) hp (table H hi) q)
    (ok : ∀ j, Binary.Printed hp (Names.grammar H hi) W (z j))
    (cap : ∀ j, R.le (z j).scale (FragModal.power H.ring
      (FragModal.Replay.weight (B) a) (C+1)))
    (v : Available hp (table H hi) K q a
      (line (m := B) hp (Names.varType (avoid r)) (z 0)))
    (w : Available hp (table H hi) K q a
      (line (m := B) hp (Names.varType (avoid r)) (z 1)))
    (ne : separate r → Available hp (table H hi) K q a
      (apartLine (m := B) hp (z 0) (z 1)))
    (fa : Available hp (table H hi) K q a (line (m := B) hp isForm.body (z 2)))
    (facts : ∀ j ∈ children i r, Available hp (table H hi) K q a
      (line (m := B) hp (test i j) (z 2))) :
    Emits (m := B) hp (table H hi) E q a
      (line (m := B) hp (test i r) (combine (m := M) W .bd z)) := by
  let f (j : J) := Classical.choose (ok j)
  have spec (j) := Classical.choose_spec (ok j)
  have eq (j) : z j = wrap (m := B) hp W (f j) := (spec j).2.2.2
  have u := rate hr (GuardBridge.closed H hi FragU.cleanLength (length_meaning H hi))
    (f := f) hq (fun j => (spec j).1) (fun j => (spec j).2.1)
    (fun j => H.ring.trans (spec j).2.2.1 (cap j))
  rw [output,Atomic.arg,line_print,Atomic.body_word H hi (Or.inr (Or.inr rfl)),← funext eq] at u
  apply u
  have ep (j) : print (m := B) hp f (prev W j) = z j := by
    rw [prev,Atomic.print_prefix H hi,eq];rfl
  have arg (j) (F : Fm) :
      print (m := B) hp f (NodeCert.cert F (Atomic.arg (prev W j))) = line (m := B) hp F (z j) := by
    rw [Atomic.arg,line_print,ep]
  intro A h
  simp only [assumptions,premises,List.mem_cons,List.mem_map] at h
  rcases h with rfl|rfl|rfl|rfl|⟨j,hj,rfl⟩
  · rw [arg]; exact v
  · rw [arg]; exact w
  · rw [arg]; exact fa
  · unfold extra
    split
    · next h =>
      have g := ne h
      rw [← ep,← ep] at g
      exact g
    · rw [arg]; exact fa
  · rw [arg]; exact facts j hj

variable {n : D} {t p v w a q b : H.ring.Word} {d : Nat}

private theorem name_printed {x : H.ring.Word} (h : Names.graph W (M) v x) :
    Binary.Printed hp (Names.grammar H hi) W x := by
  obtain ⟨y,g,rfl⟩ := Names.unwrapped h
  exact Binary.printed_wrap _ _ (FragName.Templates.Describes.out g).2.1

private theorem name_cost {x u : H.ring.Word} (h : Names.graph W (M) v x)
    (le : R.le v.scale u.scale) :
    R.le x.scale (FragModal.power H.ring (FragModal.Replay.weight (B) u) (cost W + 1)) := by
  have e : Names.cost W ≤ cost W + 1 :=
    Nat.le_trans (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _)) (Nat.le_succ _)
  have u' := H.ring.trans le (FragWord.Word.left_le_cat_scale (M).ind.laws u (M).stream.sep)
  exact H.ring.trans (Names.graph_out h).2.2.2 (H.ring.trans (FragTable.power_mono (m := M) u' _)
    (FragModal.Replay.power_le_power (m := B) ((M).stream.cat u (M).stream.sep) e))

theorem step (typed : Names.Typed hi W C) (sep : Separation hp i hi W L)
    (rate : Rules hi W (cost W) (C+(L+L)) E r)
    (ht : (M).stream.checked (row W d (M) n p) t)
    (inv : invariant i (m := M) t q)
    (hv : v.isName) (hw : w.isName) (ha : tallies.form (M) a)
    (node : (layout W).node (Names.graph W (M)) t (source (m := M) v w a) b)
    (hr : r ∈ requests i) (need : needed i (source (m := M) v w a) r) :
    Gives (m := M) i E q (source (m := M) v w a) b r := by
  have req := (requirements hv hw ha i r).mp
    ((of_form (tallies.form_bd hv hw ha) i r).mpr need)
  obtain ⟨al,dv,dw,ne,hs⟩ := req
  obtain ⟨x,y,z,hx,hy,hz,rfl⟩ := Layout.node_ternary
    (N := Names.graph W (M)) (fun h => (Names.graph_out h).1)
    (d := .bd) (a := v) (b := w) (c := a) (j := false) (l := false) (s := true) node rfl hv hw
  change Names.graph W (M) v x at hx
  change Names.graph W (M) w y at hy
  have look := (Layout.input_form hz).2
  let A := source (m := M) v w a
  have right : R.le ((M).stream.cat w a).scale A.scale := H.ring.trans
    (FragWord.Word.right_le_cat_scale (M).ind.laws v ((M).stream.cat w a)) (FragWord.Word.right_le_cat_scale (M).ind.laws ((M).R.word [.bd]) _)
  have vl : R.le v.scale A.scale := H.ring.trans
    (FragWord.Word.left_le_cat_scale (M).ind.laws v ((M).stream.cat w a))
    (FragWord.Word.right_le_cat_scale (M).ind.laws ((M).R.word [.bd]) _)
  have wl := H.ring.trans (FragWord.Word.left_le_cat_scale (M).ind.laws w a) right
  have al' := H.ring.trans (FragWord.Word.right_le_cat_scale (M).ind.laws w a) right
  have br := FragWord.Word.left_le_cat_scale (M).ind.laws A (M).stream.sep
  let f (j : J) := if j = 0 then x else if j = 1 then y else z
  have ok (j : J) : Binary.Printed hp (Names.grammar H hi) W (f j) := by
    have e := (by decide : ∀ j : J, j = 0 ∨ j = 1 ∨ j = 2) j
    rcases e with rfl|rfl|rfl
    · exact name_printed hx
    · exact name_printed hy
    · exact Wrapped.printed (stored_wrap ht look)
  have cap (j : J) : R.le (f j).scale
      (FragModal.power H.ring (FragModal.Replay.weight (B) A) (cost W+1)) := by
    have e := (by decide : ∀ j : J, j = 0 ∨ j = 1 ∨ j = 2) j
    rcases e with rfl|rfl|rfl
    · exact name_cost (H := H) (hi := hi) hx vl
    · exact name_cost (H := H) (hi := hi) hy wl
    · exact Binary.stored_cost (H := H) (hi := hi) ht look al'
  have earlier (j) (hj : j ∈ requests i) (need : needed i (m := M) a j) :
      Available hp (table H hi) (C+(L+L)) q A (line (m := B) hp (test i j) z) := by
    obtain ⟨u,hu⟩ := look
    have h := inv.2 u _ _ hu j hj need
    unfold cert at h
    rw [Binary.line_change H hi] at h
    exact Available.earlier h _ _
  have hq := inv.1
  unfold good labels at hq
  rw [FragU.Checker.labels_eq H hi FragU.cleanLength (length_meaning H hi)] at hq
  unfold Gives labels cert
  rw [FragU.Checker.labels_eq H hi FragU.cleanLength (length_meaning H hi),Binary.line_change H hi]
  exact emit (H := H) (z := f) (a := A) al rate hq ok cap
    (typed.available hx dv (H.ring.trans vl br) (Nat.le_add_right ..))
    (typed.available hy dw (H.ring.trans wl br) (Nat.le_add_right ..))
    (fun h => Names.graph_apart_available sep hx hy (ne h)
      (H.ring.trans vl br) (H.ring.trans wl br) (Nat.le_add_left ..))
    (earlier .form (by simp [requests]) trivial)
    (fun j hj => earlier j (valid_requests hr j hj) ((of_form ha i j).mp (hs j hj)))

end
end SIT.FragNode.Pass.Bd

namespace SIT.FragNode.Pass
open FragBuss FragScan FragPositive Words
open FragScan.Grammar (tallies)
open FragTable (Model)
noncomputable section

def ProduceBd (i E : Nat) (W : List Nat) (m : Model) :=
  ∀ {d : Nat} {n : m.D} {p t q v w a b : m.R.Word},
    m.stream.checked (row W d m n p) t → invariant i t q →
    v.isName → w.isName → tallies.form m a →
    (layout W).node (Names.graph W m) t (m.R.word [.bd] ⋄ v ⋄ w ⋄ a) b →
    ∀ r ∈ requests i, needed i (m.R.word [.bd] ⋄ v ⋄ w ⋄ a) r →
      Gives i E q (m.R.word [.bd] ⋄ v ⋄ w ⋄ a) b r

theorem produce_bd {i : Nat} (hi : 1 ≤ i) :
    ∃ xs : List Nat, ∀ W : List Nat, 0 ∉ W → (∀ j ∈ xs, j ≠ 0 → j ∈ W) →
      ∃ E : Nat, ∀ {D : Type} {R : Ops D} (H : R.Models i), ProduceBd i E W (words H hi) := by
  obtain ⟨xs,c⟩ := Names.table_blocks hi
  obtain ⟨ys,g⟩ := Bd.library hi (requests i)
  refine ⟨xs++ys,?_⟩
  intro W hw cov
  obtain ⟨_,L,_,_,C,_,sep,_,_,typed⟩ := c W hw (fun j h => cov j (List.mem_append_left _ h))
  obtain ⟨E,f⟩ := g W hw (fun j h => cov j (List.mem_append_right _ h)) (cost W) (C+(L+L))
  refine ⟨E,?_⟩
  intro D R H d n p t q v w a b ht inv hv hw ha node r hr need
  exact Bd.step (H := H) typed sep (f r hr) ht inv hv hw ha node hr need

end
end SIT.FragNode.Pass

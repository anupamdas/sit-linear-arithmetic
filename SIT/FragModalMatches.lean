import SIT.FragNodeBare
import SIT.FragNodePrinted
import SIT.FragModalBinaryMatch

/-!
# Generalization and caching on the completed table

The only inputs used here are the checked rows, their coverage and the
certificate prefix. Intermediate formula words are never assumed standard.
-/
namespace SIT.FragNode.Pass
open FragScan FragScan.Grammar FragModal.Replay FragNode.Layout
open FragTable (Model)
noncomputable section
variable {m : Model} {i d : Nat} {W : List Nat} {n : m.D} {p t a b q : m.R.Word}

theorem Full.access (h : Full W d n p t) (ha : m.stream.member p a) :
    m.stream.lookup t a (value m.stream t a) := by
  obtain ⟨b,hb⟩ := (h.2 a).mp (tree.marked_root n _ ha)
  rwa [value_of_lookup m.stream h.1.2.1 hb]

theorem Full.node (h : Full W d n p t) (ha : m.stream.member p a) :
    (layout W).node (Names.graph W m) t a (value m.stream t a) := by
  obtain ⟨u,hu⟩ := h.access ha
  exact node_extend (node_before (W := W) (d := d) h.1 hu (Or.inl (tree.marked_root n _ ha)))
    (row_pref hu)

theorem Full.read_eq (h : Full W d n p t) (hb : m.stream.lookup t a b) :
    FragModal.Replay.value m.stream t a = b := value_of_lookup m.stream h.1.2.1 hb

theorem Full.bound (h : Full W d n p t) (ha : m.stream.member p a) :
    m.M.le (FragModal.Replay.value m.stream t a).scale (FragTable.power m a.scale (cost W)) :=
  stored_bound (W := W) (d := d) h.1 (h.access ha)

theorem Full.wrapped (h : Full W d n p t) (ha : m.stream.member p a) :
    Wrapped W (FragModal.Replay.value m.stream t a) :=
  stored_wrap (W := W) (k := d) h.1 (h.access ha)

theorem Full.certificate (h : Full W d n p t) (ct : certified i t q) (ha : m.stream.member p a) :
    m.stream.member q (cert i (FragModal.Replay.value m.stream t a) .form) := by
  obtain ⟨u,hu⟩ := h.access ha
  exact ct u _ _ hu .form (by simp [requests]) trivial

theorem Full.arrow_eq {x y : m.R.Word} (h : Full W d n p t)
    (ha : m.stream.member p (m.R.word [.imp] ⋄ x ⋄ y)) (hx : tallies.form m x) :
    value m.stream t (m.R.word [.imp] ⋄ x ⋄ y) =
      m.R.word ((layout W).header .imp) ⋄ m.R.word ((layout W).pre .imp 1) ⋄
      value m.stream t x ⋄ m.R.word ((layout W).pre .imp 0) ⋄ value m.stream t y := by
  obtain ⟨u,v,hu,hv,e⟩ := node_binary (j := true) (l := true)
    (fun g => (Names.graph_out g).1) (h.node ha) rfl hx
  rw [h.read_eq (input_form hu).2,h.read_eq (input_form hv).2,e]

theorem Full.all_eq {x y : m.R.Word} (h : Full W d n p t)
    (ha : m.stream.member p (m.R.word [.all] ⋄ x ⋄ y)) (hx : x.isName) :
    ∃ u, Names.graph W m x u ∧ value m.stream t (m.R.word [.all] ⋄ x ⋄ y) =
      m.R.word ((layout W).header .all) ⋄ m.R.word ((layout W).pre .all 1) ⋄
      u ⋄ m.R.word ((layout W).pre .all 0) ⋄ value m.stream t y := by
  obtain ⟨u,v,hu,hv,e⟩ := node_binary (j := false) (l := true)
    (fun g => (Names.graph_out g).1) (h.node ha) rfl hx
  exact ⟨u,hu,by rw [h.read_eq (input_form hv).2,e]⟩

end
end SIT.FragNode.Pass

namespace SIT.FragPositive.Binary
open FragNode FragNode.Pass FragNode.Names FragModal FragModal.Replay
open FragBuss
open FragScan (Inside)
open FragScan.Grammar (tallies)
open FragName.Templates (Certificates)
noncomputable section

variable {i d C K : Nat} {W : List Nat} {D : Type} {R : Ops D}
    {H : R.Models i} {hi : 1 ≤ i} {n : D} {p t a b q : H.ring.Word}
local notation "μ" => words H hi
local notation "M" => bundle H hi
local notation "g" => grammar H hi
local notation "S" => FragTable.Model.stream (words H hi)

theorem print_transfer {P : Type} (H : R.Models i) (hi : 1 ≤ i) (f : P → H.ring.Word) (A : Form P) :
    Model.print (m := (words H hi).h.toGraphModel) (FragBuss.positive (Nat.le_refl _)) f A =
      Model.print (m := bundle H hi) (hp hi) f A := by
  induction A with
  | atom | hole => rfl
  | _ => simp only [Model.print, *] <;> rfl

theorem cert_transfer (H : R.Models i) (hi : 1 ≤ i) (x : H.ring.Word) (r : Request) :
    Pass.cert (m := words H hi) i x r = line (m := bundle H hi) (hp hi) (Pass.test i r) x :=
  print_transfer H hi (fun _ : Bool => x) _

def read (H : R.Models i) (hi : 1 ≤ i) (t a : H.ring.Word) :=
  lifted (m := bundle H hi) (hp hi) i (value (words H hi).stream t a)

def lineCost (i : Nat) (W : List Nat) :=
  (Pass.cost W + 1) * ((liftPattern (checker i)).len + 1)

private theorem scale_weight (e : Inside (m := μ) a b) : R.le a.scale (FragModal.Replay.weight (M) b) :=
  (M).R.trans e.le ((M).R.le_mul_of_pos_right _ (((M).R.lt_emb 0 16).mpr (by decide)))

private theorem line_bound (h : Full W d (m := μ) n p t) (ha : (S).member p a)
    (e : Inside (m := μ) a b) (ck : Pass.cost W ≤ K + 1) :
    R.le (value (S) t a).scale (power H.ring (FragModal.Replay.weight (M) b) (K+1)) :=
  H.ring.trans (h.bound ha) (H.ring.trans (power_le_power (m := M) a ck)
    (power_mono (R := H.ring) (scale_weight e) _))

theorem line_form (h : Full W d (m := μ) n p t) (ha : (S).member p a)
    (ck : lineCost i W ≤ K) :
    (g).form (read H hi t a) ∧ (S).clean (read H hi t a) ∧
    R.le (FragModal.Replay.weight (M) (read H hi t a)) (power H.ring (FragModal.Replay.weight (M) a) K) := by
  let x := value (S) t a
  have hx : tallies.form (μ) x := (h.wrapped ha).form
  have o := FragName.Templates.ok_print (hp := hp hi) (f := fun _ : Unit => x)
    (FragCheck.GuardBridge.closed H hi FragU.cleanLength (length_meaning H hi))
    (fun _ => ⟨hx,hx.1.1.clean⟩) (liftPattern (checker i))
  refine ⟨o.1,o.2,?_⟩
  have hs := line_bound (K := Pass.cost W) h ha (Inside.refl (m := μ) a) (Nat.le_succ _)
  have le := FragCalc.Stable.line_cost (hp := hp hi) (m := M) (f := fun _ : Unit => x)
    (a := a) (C := Pass.cost W) (fun _ => hs) (liftPattern (checker i))
  exact H.ring.trans le (power_le_power (m := M) ((S).cat a (S).sep) ck)

def Axioms (H : R.Models i) (hi : 1 ≤ i) (K : Nat)
    (p t s : H.ring.Word) :=
  ∀ a u, (stream H hi).member p a → (grammar H hi).ax (hp hi) a →
    Pref (m := bundle H hi) (hp hi) s u → Good (m := bundle H hi) (hp hi) (table H hi) u →
    Emits (m := bundle H hi) (hp hi) (table H hi) K u a (read H hi t a)

theorem match_lines (h : Full W d (m := μ) n p t) (src : Good (m := M) (hp hi) (table H hi) p)
    (ct : Pass.certified i (m := μ) t q) (lib : Library i W)
    (names : Certificates (hp hi) i hi W C)
    (ck : C ≤ K) (wk : Pass.cost W ≤ K+1) (nk : Names.cost W ≤ K+1)
    {B J : Nat} (lk : lineCost i W ≤ J) (bk : B ≤ J)
    (rate : UniformRate (lib.kit hi) K K J) (ax : Axioms H hi B p t q) :
    Templates (m := M) (hp hi) (table H hi) (read H hi t) J p q := by
  have closed := FragCheck.GuardBridge.closed H hi FragU.cleanLength (length_meaning H hi)
  have form {x : H.ring.Word} (hx : (S).member p x) : tallies.form (μ) x := by
    obtain ⟨r,hr⟩ := hx
    exact (src.2 r x hr).1
  refine ⟨fun _ ha => line_form h ha lk,fun _ _ _ _ ha hb => (form ha).prefix (form hb),
    fun a u ha hx e ok => (ax a u ha hx e ok).raise bk,?_,?_⟩
  · intro a u v b ha hv hb e _ ok prev
    apply rate closed ok
    subst a
    obtain ⟨x,hx,eq⟩ := h.all_eq (m := μ) (x := v) (y := b) ha hv
    obtain ⟨r,hr,er⟩ := Names.unwrapped hx
    have pr : Printed (hp hi) (g) W x := er.symm ▸
      printed_wrap (m := M) (hp hi) W (FragName.Templates.Describes.out hr).2.1
    obtain ⟨z,hz⟩ := FragName.Templates.flag_exists (m := M) v
    have iv := (Inside.left (m := μ) v b).trans (Inside.right (m := μ) ((μ).R.word [.all]) _)
    have ib := (Inside.right (m := μ) v b).trans (Inside.right (m := μ) ((μ).R.word [.all]) _)
    have le := scale_weight (H := H) (hi := hi) iv
    have bound := H.ring.trans (Names.graph_out hx).2.2.2 (H.ring.trans
      (power_le_power (m := M) v nk) (power_mono (R := H.ring) le _))
    unfold read
    change Hit _ _ _ _ _ _ (lifted (m := M) (hp hi) i (value (S) t (FragScan.join (m := μ) ((μ).R.word [.all]) (FragScan.join (m := μ) v b))))
    rw [eq]
    exact hit_gen hi (m := M) (h := lib) (z := z) (by cases z <;> simp [Library.kit]) pr
      ((h.wrapped hb).printed (H := H) (hi := hi)) bound (line_bound h hb ib wk)
      (graph_available (hi := hi) (H := H) names hx hz le ck) prev
  · intro u a b hab ha hb pref ok major
    apply rate closed ok
    have ea := (Inside.left (m := μ) a b).trans (Inside.right (m := μ) ((μ).R.word [.imp]) _)
    have eb := (Inside.right (m := μ) a b).trans (Inside.right (m := μ) ((μ).R.word [.imp]) _)
    have eq := h.arrow_eq (m := μ) (x := a) (y := b) hab (form ha)
    have maj : (S).member u (lifted (m := M) (hp hi) i (value (S) t
        (FragScan.join (m := μ) ((μ).R.word [.imp]) (FragScan.join (m := μ) a b)))) := major
    rw [eq] at maj
    have ca := h.certificate ct ha
    have cb := h.certificate ct hb
    rw [cert_transfer H hi] at ca cb
    exact hit_cache hi (m := M) (h := lib) (by simp [Library.kit])
      ((h.wrapped ha).printed (H := H) (hi := hi)) ((h.wrapped hb).printed (H := H) (hi := hi))
      (line_bound h ha ea wk) (line_bound h hb eb wk) maj
      (Available.earlier (pref.member ca) _ _)
      (Available.earlier (pref.member cb) _ _)

end
end SIT.FragPositive.Binary

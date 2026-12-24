import SIT.NodePass
import SIT.GenBlock
import SIT.BodyTyped

/-!
# Generalization using a checked description table

The previous proof line is lifted by lookup. The name argument
is recovered from the marked universal constructor, along with
the earlier lookup of its child. This works for nonstandard indices.
-/
namespace SIT.AuxGen
open Form Semantics RingOps Scan Stable
open Param (Model)
open OrdinaryH (checker labels)
open NameDescriptions (headers Describes)
open WordReplay (liftWord Good Emits Available tableLift tableLift_hit)
open Scan.Grammar (counts Tallies)
open NodeLayout (layout)
open BodyPass.Layout (node_at node_binary input_form)

variable {m : Model} {k C D E : Nat} {q a b x y p t r v : m.R.Word}
    {W : List Nat} {z : Bool} {n : m.D}

theorem remove_headers (W : List Nat) (h : counts.form m (m.R.word (headers W) ⋄ y)) :
    counts.form m y := by
  induction W with
  | nil =>
    change counts.form m ((m.R.stream m.ind).empty ⋄ y) at h
    rwa [leftId] at h
  | cons i is ih =>
    rw [headers,literal_cons,literal_append,assoc,assoc] at h
    obtain ⟨x,a,e,hx,u,v,he,hu,hv⟩ := (Tallies.tag_form_iff .all (by decide)).mp h
    obtain ⟨_,rfl⟩ := Word.name_prefix m.ind (Word.var_name m.ind m.R i) hx e
    have hv' : v = (m.R.stream m.ind).empty := hv
    rw [hv',rightId] at he
    apply ih
    rw [he]
    exact hu

theorem printed_of_rule (h : (layout W).rule counts m n r k p a y) (hf : counts.form m y) :
    Printed W y := by
  suffices ∃ v, y = m.R.word (headers W) ⋄ v by
    obtain ⟨v,rfl⟩ := this
    exact ⟨v,remove_headers W hf,Word.right_le_cat_scale m.ind _ _,rfl⟩
  rcases h with ⟨_,d,_,_,u,_,he,_⟩ | ⟨_,he⟩
  · rw [he]
    change ∃ v, m.R.word (NodeLayout.header W d) ⋄ u = _
    simp only [NodeLayout.header,literal_append,assoc]
    exact ⟨_,rfl⟩
  · rw [he]
    change ∃ v, m.R.word (Words.word (NodeLayout.binary W .eq _ _)) = _
    rw [NodeLayout.binary,NameDescriptions.word_wrap,literal_append]
    exact ⟨_,rfl⟩

theorem part_le (e : y = combine W a b) :
    m.M.le a.scale y.scale ∧ m.M.le b.scale y.scale := by
  rw [e,combine]
  have h := m.R.trans (Word.right_le_cat_scale m.ind (m.R.word ((layout W).pre .all 1))
      (a ⋄ m.R.word ((layout W).pre .all 0) ⋄ b))
    (Word.right_le_cat_scale m.ind (m.R.word ((layout W).header .all)) _)
  exact ⟨m.R.trans (Word.left_le_cat_scale m.ind _ _) h,
    m.R.trans (Word.right_le_cat_scale m.ind _ _) (m.R.trans (Word.right_le_cat_scale m.ind _ _) h)⟩

def Certifier (W : List Nat) (D : Nat) :=
  ∀ {m : Model} {n : m.D} {v x : m.R.Word}, Describes W n v x →
    ∃ z, NameTemplates.Proof (power m v.scale D) (NameTemplates.line z x)

theorem invoke (rates : ∀ z, Rate (layout W).cost D E (prem W z) (star (body W)))
    (certify : Certifier W D)
    (checked : (m.R.stream m.ind).checked (fun r => (layout W).row counts m n r k p) t)
    (full : ∀ w, counts.markGrammar.tree.marked m n p (k+1) w ↔
      ∃ b, (m.R.stream m.ind).lookup t w b)
    (typed : ∀ w b, (m.R.stream m.ind).lookup t w b → counts.form m b)
    (ha : (m.R.stream m.ind).member p a) (hv : (labels m).name v)
    (he : a = (labels m).allTag ⋄ v ⋄ b)
    (hq : Good (labels m) q) (hb : (m.R.stream m.ind).member q (tableLift checker t b)) :
    Emits (labels m) E q a (tableLift checker t a) := by
  let S := m.R.stream m.ind
  change a = m.R.word [.all] ⋄ v ⋄ b at he
  subst a
  let a := m.R.word [.all] ⋄ v ⋄ b
  have mark := counts.markGrammar.tree.marked_root n k ha
  obtain ⟨y,hy⟩ := (full a).mp (ModelMark.Tree.marked_mono mark (Nat.le_succ _))
  have node := node_at checked hy mark (Nat.le_refl _)
  obtain ⟨u,w,hu,hw,e⟩ :=
    node_binary (j := false) (l := true) node rfl hv
  have hn : Describes W n v u := hu
  have ew := (input_form hw).2
  rw [tableLift_hit checker checked.2.1 ew] at hb
  have hw' : Printed W w := by
    obtain ⟨r,hr⟩ := ew
    exact printed_of_rule (checked.2.2 r b w hr).1 (typed b w ⟨r,hr⟩)
  change y = combine W u w at e
  rw [tableLift_hit checker checked.2.1 hy,e]
  have hl : m.M.le y.scale (power m (ModelMark.weight m a) ((layout W).cost+1)) := by
    obtain ⟨r,hr⟩ := hy
    obtain ⟨_,_,_,rfl,le⟩ := checked.2.2 _ _ _ hr
    have h₁ := Word.left_le_cat_scale m.ind a S.sep
    exact m.R.trans le (m.R.trans (power_mono h₁ _) (power_le_power (a ⋄ S.sep) (Nat.le_succ _)))
  obtain ⟨z,proof⟩ := certify hn
  have lv : m.M.le v.scale (ModelMark.weight m a) :=
    m.R.trans (Word.left_le_cat_scale m.ind v b)
      (m.R.trans (Word.right_le_cat_scale m.ind (m.R.word [.all]) _)
        (Word.left_le_cat_scale m.ind a S.sep))
  obtain ⟨w',le,acc⟩ := proof.mono (power_mono lv D)
  exact emit (rates z) hq (NameTemplates.unwrapped hn) hw'
    (m.R.trans (part_le e).1 hl) (m.R.trans (part_le e).2 hl)
    (Available.proof acc le) hb

/-- Generalization component of OrdinaryH.Blocks. Only the lifted
child needs to be in the output so far. -/
def Case (W : List Nat) (E : Nat) :=
  ∀ {m : Model} {k : Nat} {A : Fm} {p t a q v b : m.R.Word},
    NodeLayout.Data W k A p t →
    (m.R.stream m.ind).member p a → (labels m).name v →
    a = (labels m).allTag ⋄ v ⋄ b → Good (labels m) q →
    (m.R.stream m.ind).member q (tableLift checker t b) →
    Emits (labels m) E q a (tableLift checker t a)

theorem of_names :
    ∃ xs : List Nat, ∀ W, (∀ i ∈ xs, i ≠ 0 → i ∈ W) →
      ∀ D, Certifier W D → ∃ E, Case W E := by
  obtain ⟨xs,h⟩ := uniform
  refine ⟨xs,?_⟩
  intro W hw D name
  obtain ⟨E,g⟩ := h W hw (layout W).cost D
  refine ⟨E,?_⟩
  intro m k A p t a q v b data ha hv he hq hb
  exact invoke g name data.checked data.full data.forms ha hv he hq hb

end SIT.AuxGen

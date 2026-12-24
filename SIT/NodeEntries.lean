import SIT.NodePass

/-!
# Equations for the exact words used by the replay blocks

Table entries strip to a well-formed body after removing the fixed
prefix. The implication and generalization equations hold for arbitrary
line words, even if their arguments are individually nonstandard.
-/

namespace SIT.NodeLayout
open Semantics.RingOps Scan Words OrdinaryH
open Scan.Grammar (counts slots)
open Param (Model)
open SIT.WordReplay
open NameDescriptions (headers)
open BodyPass.Layout (node_binary input_form)

variable {W : List Nat} {k : Nat} {m : Model} {p t a b c v : m.R.Word} {A : Fm}

theorem Data.read_lookup (h : Data W k A p t)
    (ha : (m.R.stream m.ind).member p a) :
    (m.R.stream m.ind).lookup t a (read t a) := by
  obtain ⟨b,hb⟩ := h.entry ha
  rw [read_hit h.checked.2.1 hb]
  exact hb

theorem Data.form (h : Data W k A p t)
    (ha : (m.R.stream m.ind).member p a) : counts.form m a := by
  obtain ⟨r,hr⟩ := ha
  exact (h.source.1.2 r a hr).1

theorem Data.read_cost (h : Data W k A p t)
    (ha : (m.R.stream m.ind).member p a) :
    m.M.le (read t a).scale (power m a.scale (layout W).cost) :=
  h.entry_cost (h.read_lookup ha)

theorem Data.read_form (h : Data W k A p t)
    (ha : (m.R.stream m.ind).member p a) : counts.form m (read t a) :=
  h.forms _ _ (h.read_lookup ha)

theorem Data.read_node (h : Data W k A p t)
    (ha : (m.R.stream m.ind).member p a) :
    (layout W).node counts m h.cap t a (read t a) :=
  h.node ha (h.read_lookup ha)

/-- The unwrapped word is itself a formula, even for the fallback. -/
theorem Data.unwrapped (h : Data W k A p t)
    (hit : (m.R.stream m.ind).lookup t a b) :
    ∃ u : m.R.Word, counts.form m u ∧ m.M.le u.scale b.scale ∧
      b = m.R.word (headers W) ⋄ u := by
  suffices ∃ u, counts.form m u ∧ b = m.R.word (headers W) ⋄ u by
    obtain ⟨u,hu,rfl⟩ := this
    exact ⟨u,hu,Word.right_le_cat_scale m.ind _ _,rfl⟩
  obtain ⟨r,hr⟩ := hit
  rcases (h.checked.2.2 _ _ _ hr).1 with ⟨_,node⟩|⟨_,rfl⟩
  · obtain ⟨d,hd,x,y,_,rfl,parts⟩ :=
      BodyPass.Layout.node_extend node (BodyPass.Layout.row_pref hr)
    have ne : slots d ≠ [] := by
      cases d <;> simp [slots,Scan.Grammar.formTags] at hd ⊢
    obtain ⟨j,bs,e⟩ := List.exists_cons_of_ne_nil ne
    rw [e] at parts
    obtain ⟨u,he,hu⟩ := args_typed parts (by rw [e]; exact Nat.le_refl _) h.forms
    rw [e,if_neg (Nat.lt_irrefl _)] at he
    change y = (m.R.stream m.ind).empty ⋄ u at he
    rw [leftId] at he
    refine ⟨_,header_form [] d hu,?_⟩
    have eh : (layout W).header d = headers W ++ header [] d := by
      change header W d = _
      simp [header,headers,List.append_assoc]
    rw [eh,he]
    exact (congrArg (fun w => w ⋄ u) (m.R.word_append m.ind _ _)).trans (assoc ..)
  · change ∃ u, counts.form m u ∧
      m.R.word (word (binary W .eq (ref W 0) (ref W 0))) = _
    rw [binary, NameDescriptions.word_wrap, m.R.word_append m.ind]
    exact ⟨_,counts.form_word _,rfl⟩

noncomputable def joined (W : List Nat) (d : Tok) (u v : m.R.Word) :=
  m.R.word ((layout W).header d) ⋄ m.R.word ((layout W).pre d 1) ⋄ u ⋄
    m.R.word ((layout W).pre d 0) ⋄ v

theorem Data.read_imp (h : Data W k A p t)
    (hi : (m.R.stream m.ind).member p (arrow (labels m) a b))
    (ha : (m.R.stream m.ind).member p a) :
    read t (arrow (labels m) a b) = joined W .imp (read t a) (read t b) := by
  have hx := h.read_node hi
  change (layout W).node counts m h.cap t (m.R.word [.imp] ⋄ a ⋄ b) _ at hx
  obtain ⟨u,v,hu,hv,he⟩ := node_binary (j := true) (l := true) hx rfl (h.form ha)
  rw [read_hit h.checked.2.1 (input_form hu).2,read_hit h.checked.2.1 (input_form hv).2]
  exact he

theorem Data.lift_imp (h : Data W k A p t)
    (hi : (m.R.stream m.ind).member p (arrow (labels m) a b))
    (ha : (m.R.stream m.ind).member p a) :
    tableLift checker t (arrow (labels m) a b) =
      liftWord checker (joined W .imp (read t a) (read t b)) :=
  congrArg (liftWord checker) (h.read_imp hi ha)

theorem Data.read_all (h : Data W k A p t)
    (hi : (m.R.stream m.ind).member p a) (hv : v.isName)
    (e : a = (labels m).allTag ⋄ v ⋄ b) :
    ∃ u, NameDescriptions.Describes W h.cap v u ∧
      read t a = joined W .all u (read t b) := by
  subst a
  have hx := h.read_node hi
  change (layout W).node counts m h.cap t (m.R.word [.all] ⋄ v ⋄ b) _ at hx
  obtain ⟨u,z,hu,hz,he⟩ := node_binary (j := false) (l := true) hx rfl hv
  exact ⟨u,hu,he.trans (congrArg (joined W .all u)
    (read_hit h.checked.2.1 (input_form hz).2).symm)⟩

theorem Data.lift_all (h : Data W k A p t)
    (hi : (m.R.stream m.ind).member p a) (hv : v.isName)
    (e : a = (labels m).allTag ⋄ v ⋄ b) :
    ∃ u, NameDescriptions.Describes W h.cap v u ∧
      tableLift checker t a = liftWord checker (joined W .all u (read t b)) := by
  obtain ⟨u,hu,he⟩ := h.read_all hi hv e
  exact ⟨u,hu,congrArg (liftWord checker) he⟩

end SIT.NodeLayout

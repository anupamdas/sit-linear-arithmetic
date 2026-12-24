import SIT.NodeLayout
import SIT.NameTyped

/-!
# A bounded table of well-formed descriptions for ordinary proof words

The invariant includes a successful arity and argument-sort scan on
every value. No satisfaction predicate is applied to an internal word.
-/
namespace SIT.NodeLayout
open Semantics.RingOps Scan Words
open Scan.Grammar (counts slots formTags)
open Param (Model)

variable {m : Model} {W : List Nat} {x y a z r p : m.R.Word} {d : Tok}
  {k : Nat} {n : m.D} {j : Bool} {bs : List Bool}

private theorem cat (ts us : List Tok) : m.R.word (ts ++ us) = m.R.word ts ⋄ m.R.word us :=
  m.R.word_append m.ind ts us

private theorem ni : m.R.word [.neg,.imp] = m.R.word [.neg] ⋄ m.R.word [.imp] :=
  cat [.neg] [.imp]

private theorem avi :
    m.R.word [.all,.v,.imp] = m.R.word [.all] ⋄ m.R.word (varWord 0) ⋄ m.R.word [.imp] :=
  (cat [.all] [.v,.imp]).trans (congrArg (join _) (cat [.v] [.imp]))

theorem binder_form (k : Nat) (h : counts.form m y) :
    counts.form m (m.R.word (binder k) ⋄ y) := by
  have nh : m.R.word [.neg,.all] = m.R.word [.neg] ⋄ m.R.word [.all] :=
    cat [.neg] [.all]
  simp only [binder,cat,nh,assoc]
  exact counts.form_neg (counts.form_all (Word.var_name m.ind m.R _) (counts.form_neg h))

theorem args_typed (h : (layout W).parts counts m n r d (j::bs) x y)
    (sz : (j::bs).length ≤ (slots d).length)
    (prior : ∀ a z, (m.R.stream m.ind).lookup r a z → counts.form m z) :
    ∃ u, y = m.R.word (if (j::bs).length < (slots d).length then [.neg] else []) ⋄ u ∧
      counts.form m u := by
  induction bs generalizing j x y with
  | nil =>
    obtain ⟨a,u,rfl,z,v,rfl,hz,hv⟩ := h
    have ht : counts.form m z := by
      cases j
      · exact NameDescriptions.Describes.form (W := W) (v := a) (n := n) hz
      · exact prior a z (show counts.markGrammar.form m n a ∧ _ from hz).2
    have he : v = (m.R.stream m.ind).empty := hv.2
    rw [he,rightId]
    have e : (layout W).pre d ([] : List Bool).length = pre d 0 := rfl
    rw [e,pre,if_pos rfl,List.append_nil]
    simp only [cat,avi,assoc]
    exact ⟨_,rfl,counts.form_all (Word.var_name m.ind m.R _)
      (counts.form_imp (counts.form_word _) ht)⟩
  | cons b bs ih =>
    obtain ⟨a,u,rfl,z,v,rfl,hz,hv⟩ := h
    have ht : counts.form m z := by
      cases j
      · exact NameDescriptions.Describes.form (W := W) (v := a) (n := n) hz
      · exact prior a z (show counts.markGrammar.form m n a ∧ _ from hz).2
    have lt : (b::bs).length < (slots d).length := sz
    obtain ⟨e,he,hu⟩ := ih hv (Nat.le_of_lt lt)
    rw [if_pos lt] at he
    have f : (layout W).pre d (b::bs).length = pre d (bs.length+1) := rfl
    rw [he,f,pre,if_neg (Nat.succ_ne_zero _)]
    simp only [cat,ni,avi,assoc]
    have g := counts.form_all (Word.var_name m.ind m.R 0)
      (counts.form_imp (counts.form_word (Form.eq 0 ((slots d).length-(bs.length+1)+1))) ht)
    refine ⟨_,?_,counts.form_neg (counts.form_imp g (counts.form_neg hu))⟩
    simp only [assoc]
    rfl

private theorem conj_word (A : Fm) (h : counts.form m y) :
    counts.form m (m.R.word [.neg] ⋄ m.R.word [.imp] ⋄ m.R.word (Words.word A) ⋄
        m.R.word [.neg] ⋄ y) :=
  counts.form_neg (counts.form_imp (counts.form_word A) (counts.form_neg h))

theorem header_form (W : List Nat) (d : Tok) (h : counts.form m y) :
    counts.form m (m.R.word (header W d) ⋄ y) := by
  unfold header
  split <;> simp only [cat,assoc,ni]
  · exact NameDescriptions.append_headers W (binder_form _ (conj_word _ h))
  · exact NameDescriptions.append_headers W (binder_form _ (binder_form _ (conj_word _ h)))
  · exact NameDescriptions.append_headers W
      (binder_form _ (binder_form _ (binder_form _ (conj_word _ h))))

theorem node_typed (h : (layout W).node counts m n r x y)
    (prior : ∀ a z, (m.R.stream m.ind).lookup r a z → counts.form m z) :
    counts.form m y := by
  obtain ⟨d,hd,x,y,rfl,rfl,h⟩ := h
  have ne : slots d ≠ [] := by
    cases d <;> simp [slots,formTags] at hd ⊢
  obtain ⟨b,bs,hb⟩ := List.exists_cons_of_ne_nil ne
  rw [hb] at h
  obtain ⟨u,he,hu⟩ := args_typed h (by rw [hb]; exact Nat.le_refl _) prior
  rw [hb,if_neg (Nat.lt_irrefl _)] at he
  change y = (m.R.stream m.ind).empty ⋄ u at he
  rw [leftId] at he
  rw [he]
  exact header_form W d hu

theorem rule_typed (h : (layout W).rule counts m n r k p x y)
    (prior : ∀ a z, (m.R.stream m.ind).lookup r a z → counts.form m z) :
    counts.form m y := by
  rcases h with ⟨_,h⟩|⟨_,rfl⟩
  · exact node_typed h prior
  · exact counts.form_word _

def typedSpec (W : List Nat) (k : Nat) : ModelTable.Spec where
  row m n p r a b :=
    (layout W).row counts m n r k p a b ∧ m.M.le (cap b) n ∧ counts.form m b
  aux _ _ _ _ _ := True
  aux_def := ((layout W).spec counts k).aux_def
  row_def := by
    intro Γ n p r a b c hn hp hr ha hb
    exact (((layout W).spec counts k).row_def c hn hp hr ha hb).and (counts.form_def c hn hb)

theorem power_power (m : Model) (t : m.D) (i j : Nat) :
    power m (power m t i) j = power m t (i*j) := by
  induction j with
  | zero => rfl
  | succ j ih => rw [power,ih,Nat.mul_succ,Scan.power_add]

noncomputable def degree (W : List Nat) (k : Nat) :=
  max ((layout W).exponent k) (2 + (layout W).cost * 12)

theorem typed_step (W : List Nat) (k : Nat)
    (source : ∀ a, (m.R.stream m.ind).member p a → counts.form m a)
    (live : (m.R.stream m.ind).member p a)
    (budget : m.M.le (power m p.scale (degree W k)) n) :
    m.M.le (ModelTable.cap k (layout W).cost m p) n ∧
      ModelTable.LocalStep counts.markGrammar.tree k (layout W).cost (typedSpec W k) m n p := by
  let L := layout W
  have ge : ∀ i, i ≤ degree W k → m.M.le (power m p.scale i) n :=
    fun _ h => m.R.trans (power_le_power p h) budget
  have lo : L.exponent k ≤ degree W k := Nat.le_max_left _ _
  have ge' : ∀ i, i ≤ L.exponent k → m.M.le (power m p.scale i) n :=
    fun i hi => ge i (Nat.le_trans hi lo)
  have hb := BodyPass.Layout.scale_input live
  have parse : m.M.le (cap p) n :=
    m.R.trans (BodyPass.Layout.limit_bound hb 12)
      (ge' _ (by unfold BodyPass.Layout.exponent; omega))
  have names : m.M.le (NameTrace.limit (NameDescriptions.fragments L.vars) p) n :=
    m.R.trans (BodyPass.Layout.limit_bound hb _)
      (ge' _ (by unfold BodyPass.Layout.exponent; omega))
  have size := ge' L.cost (by unfold BodyPass.Layout.exponent; omega)
  have lower : m.M.le (ModelTable.cap k L.cost m p) n :=
    ge' _ (by unfold BodyPass.Layout.exponent; omega)
  have new : ModelTable.LocalStep counts.markGrammar.tree k L.cost (typedSpec W k) m n p := by
    intro a r q ha state ready
    have plain : ModelTable.State counts.markGrammar.tree k (L.spec counts k) m n p a.code r q :=
      ⟨⟨state.1.1,state.1.2.1,fun u x y h => (state.1.2.2 u x y h).1⟩,
        state.2.1,state.2.2.1,trivial⟩
    obtain ⟨b,q',ea,eb,row,_,le,cost⟩ := L.local_step counts k source parse names size a r q
      ha plain ready
    have hr : L.row counts m n r k p a b := row
    refine ⟨b,q',ea,eb,⟨hr,?_,rule_typed hr.1 ?_⟩,trivial,le,cost⟩
    · obtain ⟨_,_,_,rfl,hle⟩ := hr
      have hi := power_mono (m.R.trans hle (power_mono (ModelMark.Tree.marked_bound ha) _)) 12
      rw [power_power] at hi
      exact m.R.trans (m.R.mul_le_mul_left _ hi)
        (m.R.trans (BodyPass.Layout.limit_bound hb _) (ge _ (Nat.le_max_right _ _)))
    · rintro x y ⟨u,hu⟩
      exact (state.1.2.2 _ _ _ hu).2.2
  exact ⟨lower,new⟩

theorem construct (W : List Nat) (k : Nat)
    (source : ∀ a, (m.R.stream m.ind).member p a → counts.form m a)
    (live : (m.R.stream m.ind).member p a)
    (budget : m.M.le (power m p.scale (degree W k)) n) :
    let S := m.R.stream m.ind
    ∃ t : m.R.Word, m.M.le t.scale n ∧
      S.checked (fun r => (layout W).row counts m n r k p) t ∧
      (∀ w, counts.markGrammar.tree.marked m n p (k+1) w ↔ ∃ b, S.lookup t w b) ∧
      (∀ w b, S.lookup t w b → counts.form m b) := by
  obtain ⟨lower,new⟩ := typed_step W k source live budget
  obtain ⟨t,ht,_,_,hr,hfull,_⟩ := ModelTable.build_bounded lower trivial new
  refine ⟨t,ht,⟨hr.1,hr.2.1,fun r a b h => (hr.2.2 r a b h).1⟩,hfull,?_⟩
  rintro w b ⟨u,hu⟩
  exact (hr.2.2 _ _ _ hu).2.2

end SIT.NodeLayout

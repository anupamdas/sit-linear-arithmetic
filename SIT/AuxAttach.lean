import SIT.GenTable
import SIT.AuxMP
import SIT.GenBlock
import SIT.NodeCert
import SIT.NodePass

/-!
# The implication cache at ordinary model words

A single fixed logical proof projects the two facts needed at MP from
the two unique existence and formation certificates. Both certificates
and the lifted major premise may be old lines in the output proof.
-/
namespace SIT.Aux.Binary
open Form Semantics Scan OrdinaryH Stable
open Param (Model)
open Arithmetic (base)
open NameTemplates (prev print_wrap)
open WordReplay (liftWord Good Emits Available arrow tableLift)
open Scan.Grammar (counts)
open NodeLayout (layout)
open Patterns (chain)

variable {m : Model} {C D E : Nat} {q a b x y : m.R.Word} {W : List Nat}

noncomputable def checked (i : Bool) := NodeCert.cert isForm (hole i)

theorem projections :
    Provable base (imp (chain [star (raw .imp),existsL,formedR] cache)
      (chain [star (raw .imp),checked false,checked true] cache)) := by
  have c : cache.WF := ⟨star_wf trivial,star_wf trivial⟩
  have r := star_wf (raw_wf .imp)
  have w (i : Bool) : (checked i).WF := NodeCert.cert_wf isForm_wf (fun _ => trivial)
  refine complete ⟨⟨r,trivial,⟨trivial,(wf_embed _).mpr isForm_wf⟩,c⟩,
      r,w _,w _,c⟩ ?_
  intro D nd M hm hi U σ replay major left right
  apply replay major ((sat_conj M U σ _ _).mp left).1
  intro b hb
  exact ((sat_conj M U (set σ 0 b) _ _).mp (((sat_conj M U σ _ _).mp right).2 b hb)).1

noncomputable def readCert (W : List Nat) (i : Bool) :=
  NodeCert.cert isForm ((fol Bool).atVar 0 (prev W i))

theorem checked_subst (W : List Nat) (i : Bool) :
    (checked i).subst (pass W 0) = readCert W i := by
  simp only [checked,NodeCert.cert,conj,ex,Form.eq,subst_embed,subst]
  rfl

noncomputable def premises (W : List Nat) :=
  [star (wrapped W .imp),readCert W false,readCert W true]

noncomputable def result (W : List Nat) :=
  imp (star (prev W false)) (star (prev W true))

theorem rate :
    ∃ names : List Nat, ∀ W : List Nat, (∀ x ∈ names, x ≠ 0 → x ∈ W) → 0 ∉ W →
      ∀ C D, ∃ E, Rate C D E (premises W) (result W) := by
  obtain ⟨names,h⟩ := stable_template (projections.mp cache_raw) 0
  refine ⟨names,?_⟩
  intro W hw h0 C D
  let d := Stable.modal base Bool
  have k := h W hw
  have pre : Stable base ((star (wrapped W .imp)).imp ((star (raw .imp)).subst (pass W 0))) := by
    unfold star
    rw [Form.subst,Form.subst,subst_embed]
    exact d.allMono (d.pre (Stable.rewrap 0 (raw_wf _) (fun _ hx =>
      raw_fresh _ (fun e => h0 (e ▸ hx)))) _) 0
  have post : cache.subst (pass W 0) = result W := by
    simp only [cache,star,subst,subst_embed]
    rfl
  simp only [chain,List.foldr,subst,checked_subst,post] at k
  have f : Stable base (chain (premises W) (result W)) := d.chain pre k
  exact f.fits.emit C D

noncomputable def combine (W : List Nat) (x y : m.R.Word) :=
  m.R.word ((layout W).header .imp) ⋄ m.R.word ((layout W).pre .imp 1) ⋄ x ⋄
    m.R.word ((layout W).pre .imp 0) ⋄ y

theorem print_body (W : List Nat) (f : Bool → m.R.Word) :
    print f (wrapped W .imp) =
      combine W (print f (prev W false)) (print f (prev W true)) := by
  rw [wrapped,print_wrap]
  have av : m.R.word [.all,.v,.imp] =
      m.R.word [.all] ⋄ m.R.word (Words.varWord 0) ⋄ m.R.word [.imp] :=
    (m.R.word_append m.ind [.all] [.v,.imp]).trans
      (congrArg (join (m.R.word [.all])) (m.R.word_append m.ind [.v] [.imp]))
  have na : m.R.word [.neg,.all] = m.R.word [.neg] ⋄ m.R.word [.all] :=
    m.R.word_append m.ind [.neg] [.all]
  have ni : m.R.word [.neg,.imp] = m.R.word [.neg] ⋄ m.R.word [.imp] :=
    m.R.word_append m.ind [.neg] [.imp]
  have hp : pass W 0 false 2 = all 0 (imp (Form.eq 0 2) (prev W false)) := rfl
  have hr : pass W 0 true 3 = all 0 (imp (Form.eq 0 3) (prev W true)) := rfl
  have hd : (layout W).header .imp = NameDescriptions.headers W ++ NodeLayout.binder 2 ++
      (NodeLayout.binder 3 ++ [.neg,.imp] ++ Words.word (ctor .imp) ++ [.neg]) := rfl
  have h₁ : (layout W).pre .imp 1 = [.neg,.imp] ++ [.all,.v,.imp] ++
      Words.word (Form.eq 0 2) := rfl
  have h₂ : (layout W).pre .imp 0 = [.neg] ++ [.all,.v,.imp] ++
      Words.word (Form.eq 0 3) := rfl
  simp only [raw,ex,conj,subst,subst_embed,hp,hr,combine,hd,h₁,h₂,NodeLayout.binder,
    literal_append,na,ni,av,assoc,print,print_embed,Form.eq,Words.word]

theorem print_star (f : Bool → m.R.Word) (A : Form Bool) :
    print f (star A) = liftWord checker (print f A) := AuxGen.print_star f A

theorem emit (h : Rate C D E (premises W) (result W)) (hq : Good (labels m) q)
    (hx : AuxGen.Printed W x) (hy : AuxGen.Printed W y)
    (sx : m.M.le x.scale (power m (ModelMark.weight m a) (C+1)))
    (sy : m.M.le y.scale (power m (ModelMark.weight m a) (C+1)))
    (major : (m.R.stream m.ind).member q (liftWord checker (combine W x y)))
    (left : Available (labels m) D q a (NodeCert.line isForm x))
    (right : Available (labels m) D q a (NodeCert.line isForm y)) :
    Emits (labels m) E q a (arrow (labels m) (liftWord checker x) (liftWord checker y)) := by
  obtain ⟨u,hu,lu,eu⟩ := hx
  obtain ⟨v,hv,lv,ev⟩ := hy
  let f := fun i : Bool => if i then v else u
  have hf (i) : counts.form m (f i) := by cases i; exact hu; exact hv
  have hs (i) : m.M.le (f i).scale (power m (ModelMark.weight m a) (C+1)) := by
    cases i
    · exact m.R.trans lu sx
    · exact m.R.trans lv sy
  have ep : print f (prev W false) = x := (print_wrap W f _).trans eu.symm
  have er : print f (prev W true) = y := (print_wrap W f _).trans ev.symm
  rw [← ep,← er,← print_star,← print_star]
  change Emits (labels m) E q a (print f (result W))
  apply h hq hf hs
  intro B hb
  simp only [premises,List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with rfl | rfl | rfl
  · rw [print_star,print_body,ep,er]
    exact Available.earlier major _ _
  · rw [readCert,NodeCert.line_print,ep]
    exact left
  · rw [readCert,NodeCert.line_print,er]
    exact right


open RingOps BodyPass.Layout WordReplay
open NodeLayout (Data)

variable {A : Fm} {k : Nat} {p t u : m.R.Word}

private theorem printed (h : Data W k A p t)
    (hx : (m.R.stream m.ind).lookup t a x) : AuxGen.Printed W x := by
  obtain ⟨r,hr⟩ := hx
  exact AuxGen.printed_of_rule (h.checked.2.2 r a x hr).1 (h.forms a x ⟨r,hr⟩)

/-- Exactly the implication block required by ordinary replay. Only
certificates for source-line roots are needed to cache an implication. -/
theorem invoke (rates : Rate (layout W).cost 0 E (premises W) (result W))
    (h : Data W k A p t)
    (ready : ∀ a x, (m.R.stream m.ind).member p a → (m.R.stream m.ind).lookup t a x →
      (m.R.stream m.ind).member q (NodeCert.line isForm x))
    (hi : (m.R.stream m.ind).member p (arrow (labels m) a b))
    (ha : (m.R.stream m.ind).member p a)
    (hb : (m.R.stream m.ind).member p b)
    (e : Pref q u) (g : Good (labels m) u)
    (hs : (m.R.stream m.ind).member u (tableLift checker t (arrow (labels m) a b))) :
    Emits (labels m) E u (arrow (labels m) a b)
      (arrow (labels m) (tableLift checker t a) (tableLift checker t b)) := by
  let S := m.R.stream m.ind
  let i := arrow (labels m) a b
  have af : counts.form m a := by
    obtain ⟨r,hr⟩ := ha
    exact (h.source.1.2 r a hr).1
  obtain ⟨z,hz⟩ := h.entry hi
  have hn : (layout W).node counts m h.cap t
      (m.R.word [.imp] ⋄ a ⋄ b) z := h.node hi hz
  obtain ⟨x,y,hx,hy,eq⟩ := node_binary (j := true) (l := true) hn rfl af
  have ex := (input_form hx).2
  have ey := (input_form hy).2
  rw [tableLift_hit checker h.checked.2.1 ex,tableLift_hit checker h.checked.2.1 ey]
  rw [tableLift_hit checker h.checked.2.1 hz,eq] at hs
  have large {w : m.R.Word} (hw : m.M.le w.scale i.scale)
      {v : m.R.Word} (hv : S.lookup t w v) :
      m.M.le v.scale (power m (ModelMark.weight m i) ((layout W).cost+1)) := by
    have le := m.R.trans hw (Word.left_le_cat_scale m.ind i S.sep)
    exact m.R.trans (h.entry_cost hv) (m.R.trans (power_mono le _)
      (power_le_power (i ⋄ S.sep) (Nat.le_succ _)))
  have right := Word.right_le_cat_scale m.ind (m.R.word [.imp]) (a ⋄ b)
  have left := m.R.trans (Word.left_le_cat_scale m.ind a b) right
  have tail := m.R.trans (Word.right_le_cat_scale m.ind a b) right
  exact emit rates g (printed h ex) (printed h ey) (large left ex) (large tail ey) hs
    (Available.earlier (pref_member e (ready a x ha ex)) _ _)
    (Available.earlier (pref_member e (ready b y hb ey)) _ _)

end SIT.Aux.Binary

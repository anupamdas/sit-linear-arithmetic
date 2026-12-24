import SIT.NodeEquation

/-!
# Charging individual constructor equations to their enclosing axiom

The parent has one literal copy of its raw graph under a vacuous
universal prefix. The forward implication needs only prefix elimination.
The full equivalence follows by prefix introduction as well.
-/
namespace SIT.NodeEquation
open Form Words Stable Scan OrdinaryH WordReplay
open Arithmetic (base)
open Param (Model)
open NameDescriptions (headers)
open Scan.Grammar (counts slots)
open NodeLayout (layout)

variable {P : Type} {m : Model} {W : List Nat}

theorem print_wrap (W : List Nat) (f : P → m.R.Word) (A : Form P) :
    print f ((fol P).prefix W A) = m.R.word (headers W) ⋄ print f A := by
  induction W with
  | nil =>
    change print f A = (m.R.stream m.ind).empty ⋄ print f A
    exact (leftId _).symm
  | cons i is ih =>
    change print f (.all i ((fol P).prefix is A)) = _
    rw [print,ih,headers,literal_cons m .all (varWord i ++ headers is),literal_append,assoc,assoc]

theorem print_pass (W : List Nat) (f : P → m.R.Word) (i : P) :
    print f (pass W 0 i 0) = m.R.word (headers W) ⋄ f i :=
  print_wrap W f (hole i 0)

noncomputable def wrapped (W : List Nat) (A : Form P) :=
  (fol P).prefix W (A.subst (pass W 0))

theorem available_of_fits (A : Form P) (h : Fits A) (C : Nat) :
    ∃ E, ∀ {m : Model} {q a : m.R.Word} {f : P → m.R.Word},
      (∀ i, counts.form m (f i)) →
      (∀ i, m.M.le (f i).scale (power m (ModelMark.weight m a) (C+1))) →
      Available (labels m) E q a (print f A) := by
  obtain ⟨k,hk⟩ := h
  refine ⟨(C+1)*k,?_⟩
  intro m q a f hf hs
  obtain ⟨p,hp,g⟩ := hk m _ f (cost_base C a) hf hs
  rw [compound] at hp
  exact Available.proof g hp

theorem forward (W : List Nat) (i : P) (A : Form P) (C : Nat) :
    ∃ E, ∀ {m : Model} {q a : m.R.Word} {f : P → m.R.Word},
      (∀ i, counts.form m (f i)) →
      (∀ i, m.M.le (f i).scale (power m (ModelMark.weight m a) (C+1))) →
      m.R.word (headers W) ⋄ f i = print f (wrapped W A) →
      Available (labels m) E q a (print f ((all 0 (imp (hole i 0) A)).subst (pass W 0))) := by
  have h : Stable base (all 0 (imp (wrapped W A) (A.subst (pass W 0)))) :=
    (Stable.unwrap _ _).gen 0
  obtain ⟨E,r⟩ := available_of_fits _ h.fits C
  refine ⟨E,?_⟩
  intro m q a f hf hs e
  rw [subst,subst,subst,print,print,print_pass,e]
  exact r hf hs

theorem equivalence (W : List Nat) (i : P) (A : Form P) (C : Nat)
    (ha : A.WF) (hf : ∀ x ∈ W, A.Fresh x) :
    ∃ E, ∀ {m : Model} {q a : m.R.Word} {f : P → m.R.Word},
      (∀ i, counts.form m (f i)) →
      (∀ i, m.M.le (f i).scale (power m (ModelMark.weight m a) (C+1))) →
      m.R.word (headers W) ⋄ f i = print f (wrapped W A) →
      Available (labels m) E q a (print f ((all 0 (iff (hole i 0) A)).subst (pass W 0))) := by
  have h : Stable base (all 0 (iff (wrapped W A) (A.subst (pass W 0)))) :=
    (Stable.iff_of_imp (Stable.unwrap _ _) (Stable.rewrap 0 ha hf)).gen 0
  obtain ⟨E,r⟩ := available_of_fits _ h.fits C
  refine ⟨E,?_⟩
  intro m q a f ht hs e
  rw [subst,subst,subst,print,print,print_pass,e]
  exact r ht hs

private theorem av : m.R.word [.all,.v,.imp] =
    m.R.word [.all] ⋄ m.R.word (varWord 0) ⋄ m.R.word [.imp] :=
  (m.R.word_append m.ind [.all] [.v,.imp]).trans
    (congrArg (join (m.R.word [.all])) (m.R.word_append m.ind [.v] [.imp]))

private theorem na : m.R.word [.neg,.all] = m.R.word [.neg] ⋄ m.R.word [.all] :=
  m.R.word_append m.ind [.neg] [.all]

private theorem ni : m.R.word [.neg,.imp] = m.R.word [.neg] ⋄ m.R.word [.imp] :=
  m.R.word_append m.ind [.neg] [.imp]

private theorem pass_at (W : List Nat) (i : P) (t : Nat) (h : t ≠ 0) :
    pass W 0 i t = all 0 (imp (Form.eq 0 t) (pass W 0 i 0)) := by
  unfold pass Logic.slot Logic.atVar
  rw [if_neg h,if_pos rfl]
  rfl

theorem print1 (W : List Nat) (f : P → m.R.Word) (d : Tok)
    (h : (slots d).length = 1) (j : P) :
    print f (wrapped W (raw1 d j)) = m.R.word ((layout W).header d) ⋄
      m.R.word ((layout W).pre d 0) ⋄ (m.R.word (headers W) ⋄ f j) := by
  rw [wrapped,print_wrap]
  have hd : (layout W).header d = headers W ++ NodeLayout.binder 2 ++
      ([.neg,.imp] ++ word (Aux.ctor1 d) ++ [.neg]) := by
    change NodeLayout.header _ _ = _
    rw [NodeLayout.header,h]
  have h₁ : (layout W).pre d 0 = [.all,.v,.imp] ++ word (Form.eq 0 2) := by
    change NodeLayout.pre _ _ = _
    rw [NodeLayout.pre,h]
    rfl
  simp only [raw1,ex,conj,subst,subst_embed,pass_at W j 2 (by decide),hd,h₁,
    NodeLayout.binder,literal_append,na,ni,av,assoc,print,print_embed,Form.eq,word,print_pass]

theorem print2 (W : List Nat) (f : P → m.R.Word) (d : Tok)
    (h : (slots d).length = 2) (j k : P) :
    print f (wrapped W (raw2 d j k)) = m.R.word ((layout W).header d) ⋄
      m.R.word ((layout W).pre d 1) ⋄ (m.R.word (headers W) ⋄ f j) ⋄
      m.R.word ((layout W).pre d 0) ⋄ (m.R.word (headers W) ⋄ f k) := by
  rw [wrapped,print_wrap]
  have hd : (layout W).header d = headers W ++ NodeLayout.binder 2 ++
      (NodeLayout.binder 3 ++ [.neg,.imp] ++ word (Aux.ctor d) ++ [.neg]) := by
    change NodeLayout.header _ _ = _
    rw [NodeLayout.header,h]
  have h₁ : (layout W).pre d 1 = [.neg,.imp] ++ [.all,.v,.imp] ++ word (Form.eq 0 2) := by
    change NodeLayout.pre _ _ = _
    rw [NodeLayout.pre,h]
    rfl
  have h₂ : (layout W).pre d 0 = [.neg] ++ [.all,.v,.imp] ++ word (Form.eq 0 3) := by
    change NodeLayout.pre _ _ = _
    rw [NodeLayout.pre,h]
    rfl
  simp only [raw2,ex,conj,subst,subst_embed,pass_at W j 2 (by decide),pass_at W k 3 (by decide),
    hd,h₁,h₂,NodeLayout.binder,literal_append,na,ni,av,assoc,print,print_embed,Form.eq,word,print_pass]

theorem print3 (W : List Nat) (f : P → m.R.Word) (d : Tok)
    (h : (slots d).length = 3) (j k l : P) :
    print f (wrapped W (raw3 d j k l)) = m.R.word ((layout W).header d) ⋄
      m.R.word ((layout W).pre d 2) ⋄ (m.R.word (headers W) ⋄ f j) ⋄
      m.R.word ((layout W).pre d 1) ⋄ (m.R.word (headers W) ⋄ f k) ⋄
      m.R.word ((layout W).pre d 0) ⋄ (m.R.word (headers W) ⋄ f l) := by
  rw [wrapped,print_wrap]
  have hd : (layout W).header d = headers W ++ NodeLayout.binder 2 ++
      (NodeLayout.binder 3 ++ NodeLayout.binder 4 ++ [.neg,.imp] ++
        word (Aux.ctor3 d) ++ [.neg]) := by
    change NodeLayout.header _ _ = _
    rw [NodeLayout.header,h]
  have h₁ : (layout W).pre d 2 = [.neg,.imp] ++ [.all,.v,.imp] ++ word (Form.eq 0 2) := by
    change NodeLayout.pre _ _ = _
    rw [NodeLayout.pre,h]
    rfl
  have h₂ : (layout W).pre d 1 = [.neg] ++ [.neg,.imp] ++ [.all,.v,.imp] ++
      word (Form.eq 0 3) := by
    change NodeLayout.pre _ _ = _
    rw [NodeLayout.pre,h]
    rfl
  have h₃ : (layout W).pre d 0 = [.neg] ++ [.all,.v,.imp] ++ word (Form.eq 0 4) := by
    change NodeLayout.pre _ _ = _
    rw [NodeLayout.pre,h]
    rfl
  simp only [raw3,ex,conj,subst,subst_embed,pass_at W j 2 (by decide),pass_at W k 3 (by decide),
    pass_at W l 4 (by decide),hd,h₁,h₂,h₃,NodeLayout.binder,literal_append,na,ni,av,assoc,
    print,print_embed,Form.eq,word,print_pass]

theorem available1 (W : List Nat) (d : Tok) (h : (slots d).length = 1)
    (i j : P) (C : Nat) :
    ∃ E, ∀ {m : Model} {q a : m.R.Word} {f : P → m.R.Word},
      (∀ i, counts.form m (f i)) →
      (∀ i, m.M.le (f i).scale (power m (ModelMark.weight m a) (C+1))) →
      m.R.word (headers W) ⋄ f i = m.R.word ((layout W).header d) ⋄
        m.R.word ((layout W).pre d 0) ⋄ (m.R.word (headers W) ⋄ f j) →
      Available (labels m) E q a (print f ((eq1 d i j).subst (pass W 0))) := by
  obtain ⟨E,r⟩ := forward W i (raw1 d j) C
  exact ⟨E,fun {_ _ _ _} hf hs e => r hf hs (e.trans (print1 _ _ _ h _).symm)⟩

theorem available2 (W : List Nat) (d : Tok) (h : (slots d).length = 2)
    (i j k : P) (C : Nat) :
    ∃ E, ∀ {m : Model} {q a : m.R.Word} {f : P → m.R.Word},
      (∀ i, counts.form m (f i)) →
      (∀ i, m.M.le (f i).scale (power m (ModelMark.weight m a) (C+1))) →
      m.R.word (headers W) ⋄ f i = m.R.word ((layout W).header d) ⋄
        m.R.word ((layout W).pre d 1) ⋄ (m.R.word (headers W) ⋄ f j) ⋄
        m.R.word ((layout W).pre d 0) ⋄ (m.R.word (headers W) ⋄ f k) →
      Available (labels m) E q a (print f ((eq2 d i j k).subst (pass W 0))) := by
  obtain ⟨E,r⟩ := forward W i (raw2 d j k) C
  exact ⟨E,fun {_ _ _ _} hf hs e => r hf hs (e.trans (print2 _ _ _ h _ _).symm)⟩

theorem available3 (W : List Nat) (d : Tok) (h : (slots d).length = 3)
    (i j k l : P) (C : Nat) :
    ∃ E, ∀ {m : Model} {q a : m.R.Word} {f : P → m.R.Word},
      (∀ i, counts.form m (f i)) →
      (∀ i, m.M.le (f i).scale (power m (ModelMark.weight m a) (C+1))) →
      m.R.word (headers W) ⋄ f i = m.R.word ((layout W).header d) ⋄
        m.R.word ((layout W).pre d 2) ⋄ (m.R.word (headers W) ⋄ f j) ⋄
        m.R.word ((layout W).pre d 1) ⋄ (m.R.word (headers W) ⋄ f k) ⋄
        m.R.word ((layout W).pre d 0) ⋄ (m.R.word (headers W) ⋄ f l) →
      Available (labels m) E q a (print f ((eq3 d i j k l).subst (pass W 0))) := by
  obtain ⟨E,r⟩ := forward W i (raw3 d j k l) C
  exact ⟨E,fun {_ _ _ _} hf hs e => r hf hs (e.trans (print3 _ _ _ h _ _ _).symm)⟩

end SIT.NodeEquation

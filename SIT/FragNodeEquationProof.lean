import SIT.FragNodeEquation
import SIT.FragCalcNameBlocks

/-!
# Charging individual constructor equations to their enclosing axiom

The parent has one literal copy of its raw graph under a vacuous
universal prefix. The forward implication needs only prefix elimination.
The full equivalence follows by prefix introduction as well.
-/
namespace SIT.FragNodeEquation
open Form Words FragModal FragModal.Model FragModal.Replay FragCalc FragCalc.Stable
open FragCheck.Pattern
open FragName.Templates (headers)
open FragScan.Grammar (slots)
open FragNode (layout)

variable {P : Type} {T : Theory} {m : Model T} {W : List Nat} (hp : T.Positive)
local infixr:70 " ⋄ " => FragWord.Word.cat (m.weak hp)

theorem print_wrap (W : List Nat) (f : P → m.R.Word) (A : Form P) :
    print hp f ((fol P).prefix W A) = m.R.word (headers W) ⋄ print hp f A := by
  induction W with
  | nil =>
    change print hp f A = (m.stream hp).empty ⋄ print hp f A
    exact ((m.stream hp).leftId _).symm
  | cons i is ih =>
    change print hp f (.all i ((fol P).prefix is A)) = _
    rw [print,ih,headers,literal_cons hp .all (varWord i ++ headers is),literal_append hp,FragWord.Word.cat_assoc,FragWord.Word.cat_assoc]

theorem print_pass (W : List Nat) (f : P → m.R.Word) (i : P) :
    print hp f (pass W 0 i 0) = m.R.word (headers W) ⋄ f i :=
  print_wrap hp W f (hole i 0)

noncomputable def wrapped (W : List Nat) (A : Form P) :=
  (fol P).prefix W (A.subst (pass W 0))

theorem available_of_fits (A : Form P) (h : Fits hp.hasWords A) (C : Nat) :
    ∃ E, ∀ {m : Model T} {g : Syntax m} {q a : m.R.Word} {f : P → m.R.Word},
      Closed hp g → (∀ i, g.form (f i)) →
      (∀ i, (m.stream hp).clean (f i)) →
      (∀ i, m.M.le (f i).scale (power m.R (FragModal.Replay.weight m a) (C+1))) →
      Available hp (g.labels hp) E q a (print hp f A) := by
  obtain ⟨k,hk⟩ := h
  refine ⟨(C+1)*k,?_⟩
  intro m g q a f c hf hc hs
  obtain ⟨p,b,t⟩ := hk m g c _ f (cost_base C a) hf hc hs
  rw [compound] at b
  exact Available.proof t b

theorem forward (W : List Nat) (i : P) (A : Form P) (C : Nat) :
    ∃ E, ∀ {m : Model T} {g : Syntax m} {q a : m.R.Word} {f : P → m.R.Word},
      Closed hp g → (∀ i, g.form (f i)) →
      (∀ i, (m.stream hp).clean (f i)) →
      (∀ i, m.M.le (f i).scale (power m.R (FragModal.Replay.weight m a) (C+1))) →
      FragWord.Word.cat (m.weak hp) (m.R.word (headers W)) (f i) = print hp f (wrapped W A) →
      Available hp (g.labels hp) E q a (print hp f ((all 0 (imp (hole i 0) A)).subst (pass W 0))) := by
  have h : Stable T.allowed T.axioms (all 0 (imp (wrapped W A) (A.subst (pass W 0)))) :=
    (Stable.unwrap _ _).gen 0
  obtain ⟨E,r⟩ := available_of_fits hp _ (h.fits hp) C
  refine ⟨E,?_⟩
  intro m g q a f c hf hc hs e
  rw [subst,subst,subst,print,print,print_pass hp,e]
  exact r c hf hc hs

theorem equivalence (W : List Nat) (i : P) (A : Form P) (C : Nat)
    (ha : A.WF) (hf : ∀ x ∈ W, A.Fresh x) :
    ∃ E, ∀ {m : Model T} {g : Syntax m} {q a : m.R.Word} {f : P → m.R.Word},
      Closed hp g → (∀ i, g.form (f i)) →
      (∀ i, (m.stream hp).clean (f i)) →
      (∀ i, m.M.le (f i).scale (power m.R (FragModal.Replay.weight m a) (C+1))) →
      FragWord.Word.cat (m.weak hp) (m.R.word (headers W)) (f i) = print hp f (wrapped W A) →
      Available hp (g.labels hp) E q a (print hp f ((all 0 (iff (hole i 0) A)).subst (pass W 0))) := by
  have h : Stable T.allowed T.axioms (all 0 (iff (wrapped W A) (A.subst (pass W 0)))) :=
    (Stable.iff_of_imp (Stable.unwrap _ _) (Stable.rewrap 0 ha hf)).gen 0
  obtain ⟨E,r⟩ := available_of_fits hp _ (h.fits hp) C
  refine ⟨E,?_⟩
  intro m g q a f c ht hc hs e
  rw [subst,subst,subst,print,print,print_pass hp,e]
  exact r c ht hc hs

private theorem av : m.R.word [.all,.v,.imp] =
    m.R.word [.all] ⋄ m.R.word (varWord 0) ⋄ m.R.word [.imp] :=
  (FragWord.word_append m.R (m.weak hp) [.all] [.v,.imp]).trans
    (congrArg (FragWord.Word.cat (m.weak hp) (m.R.word [.all])) (FragWord.word_append m.R (m.weak hp) [.v] [.imp]))

private theorem na : m.R.word [.neg,.all] = m.R.word [.neg] ⋄ m.R.word [.all] :=
  FragWord.word_append m.R (m.weak hp) [.neg] [.all]

private theorem ni : m.R.word [.neg,.imp] = m.R.word [.neg] ⋄ m.R.word [.imp] :=
  FragWord.word_append m.R (m.weak hp) [.neg] [.imp]

private theorem pass_at (W : List Nat) (i : P) (t : Nat) (h : t ≠ 0) :
    pass W 0 i t = all 0 (imp (Form.eq 0 t) (pass W 0 i 0)) := by
  unfold pass Logic.slot Logic.atVar
  rw [if_neg h,if_pos rfl]
  rfl

theorem print1 (W : List Nat) (f : P → m.R.Word) (d : Tok)
    (h : (slots d).length = 1) (j : P) :
    print hp f (wrapped W (raw1 d j)) = m.R.word ((layout W).header d) ⋄
      m.R.word ((layout W).pre d 0) ⋄ (m.R.word (headers W) ⋄ f j) := by
  rw [wrapped,print_wrap hp]
  have hd : (layout W).header d = headers W ++ FragNode.binder 2 ++
      ([.neg,.imp] ++ word (FragNode.ctor1 d).body ++ [.neg]) := by
    change FragNode.header _ _ = _
    rw [FragNode.header,h]
  have h₁ : (layout W).pre d 0 = [.all,.v,.imp] ++ word (Form.eq 0 2) := by
    change FragNode.pre _ _ = _
    rw [FragNode.pre,h]
    rfl
  simp only [raw1,ex,conj,subst,subst_embed,pass_at W j 2 (by decide),hd,h₁,
    FragNode.binder,literal_append hp.hasWords,na hp,ni hp,av hp,FragWord.Word.cat_assoc,print,print_embed,Form.eq,word,print_pass hp]

theorem print2 (W : List Nat) (f : P → m.R.Word) (d : Tok)
    (h : (slots d).length = 2) (j k : P) :
    print hp f (wrapped W (raw2 d j k)) = m.R.word ((layout W).header d) ⋄
      m.R.word ((layout W).pre d 1) ⋄ (m.R.word (headers W) ⋄ f j) ⋄
      m.R.word ((layout W).pre d 0) ⋄ (m.R.word (headers W) ⋄ f k) := by
  rw [wrapped,print_wrap hp]
  have hd : (layout W).header d = headers W ++ FragNode.binder 2 ++
      (FragNode.binder 3 ++ [.neg,.imp] ++ word (FragNode.ctor d).body ++ [.neg]) := by
    change FragNode.header _ _ = _
    rw [FragNode.header,h]
  have h₁ : (layout W).pre d 1 = [.neg,.imp] ++ [.all,.v,.imp] ++ word (Form.eq 0 2) := by
    change FragNode.pre _ _ = _
    rw [FragNode.pre,h]
    rfl
  have h₂ : (layout W).pre d 0 = [.neg] ++ [.all,.v,.imp] ++ word (Form.eq 0 3) := by
    change FragNode.pre _ _ = _
    rw [FragNode.pre,h]
    rfl
  simp only [raw2,ex,conj,subst,subst_embed,pass_at W j 2 (by decide),pass_at W k 3 (by decide),
    hd,h₁,h₂,FragNode.binder,literal_append hp.hasWords,na hp,ni hp,av hp,FragWord.Word.cat_assoc,print,print_embed,Form.eq,word,print_pass hp]

theorem print3 (W : List Nat) (f : P → m.R.Word) (d : Tok)
    (h : (slots d).length = 3) (j k l : P) :
    print hp f (wrapped W (raw3 d j k l)) = m.R.word ((layout W).header d) ⋄
      m.R.word ((layout W).pre d 2) ⋄ (m.R.word (headers W) ⋄ f j) ⋄
      m.R.word ((layout W).pre d 1) ⋄ (m.R.word (headers W) ⋄ f k) ⋄
      m.R.word ((layout W).pre d 0) ⋄ (m.R.word (headers W) ⋄ f l) := by
  rw [wrapped,print_wrap hp]
  have hd : (layout W).header d = headers W ++ FragNode.binder 2 ++
      (FragNode.binder 3 ++ FragNode.binder 4 ++ [.neg,.imp] ++
        word (FragNode.ctor3 d).body ++ [.neg]) := by
    change FragNode.header _ _ = _
    rw [FragNode.header,h]
  have h₁ : (layout W).pre d 2 = [.neg,.imp] ++ [.all,.v,.imp] ++ word (Form.eq 0 2) := by
    change FragNode.pre _ _ = _
    rw [FragNode.pre,h]
    rfl
  have h₂ : (layout W).pre d 1 = [.neg] ++ [.neg,.imp] ++ [.all,.v,.imp] ++
      word (Form.eq 0 3) := by
    change FragNode.pre _ _ = _
    rw [FragNode.pre,h]
    rfl
  have h₃ : (layout W).pre d 0 = [.neg] ++ [.all,.v,.imp] ++ word (Form.eq 0 4) := by
    change FragNode.pre _ _ = _
    rw [FragNode.pre,h]
    rfl
  simp only [raw3,ex,conj,subst,subst_embed,pass_at W j 2 (by decide),pass_at W k 3 (by decide),
    pass_at W l 4 (by decide),hd,h₁,h₂,h₃,FragNode.binder,literal_append hp.hasWords,na hp,ni hp,av hp,FragWord.Word.cat_assoc,
    print,print_embed,Form.eq,word,print_pass hp]

theorem available1 (W : List Nat) (d : Tok) (h : (slots d).length = 1)
    (i j : P) (C : Nat) :
    ∃ E, ∀ {m : Model T} {g : Syntax m} {q a : m.R.Word} {f : P → m.R.Word},
      Closed hp g → (∀ i, g.form (f i)) →
      (∀ i, (m.stream hp).clean (f i)) →
      (∀ i, m.M.le (f i).scale (power m.R (FragModal.Replay.weight m a) (C+1))) →
      FragName.Templates.wrap hp W (f i) = (FragWord.Word.cat (m.weak hp) (m.R.word ((layout W).header d))
        (FragWord.Word.cat (m.weak hp) (m.R.word ((layout W).pre d 0))
        (FragName.Templates.wrap hp W (f j)))) →
      Available hp (g.labels hp) E q a (print hp f ((eq1 d i j).subst (pass W 0))) := by
  obtain ⟨E,r⟩ := forward hp W i (raw1 d j) C
  exact ⟨E,fun {_ _ _ _ _} c hf hc hs e => r c hf hc hs (e.trans (print1 hp _ _ _ h _).symm)⟩

theorem available2 (W : List Nat) (d : Tok) (h : (slots d).length = 2)
    (i j k : P) (C : Nat) :
    ∃ E, ∀ {m : Model T} {g : Syntax m} {q a : m.R.Word} {f : P → m.R.Word},
      Closed hp g → (∀ i, g.form (f i)) →
      (∀ i, (m.stream hp).clean (f i)) →
      (∀ i, m.M.le (f i).scale (power m.R (FragModal.Replay.weight m a) (C+1))) →
      FragName.Templates.wrap hp W (f i) = (FragWord.Word.cat (m.weak hp) (m.R.word ((layout W).header d))
        (FragWord.Word.cat (m.weak hp) (m.R.word ((layout W).pre d 1))
        (FragWord.Word.cat (m.weak hp) (FragName.Templates.wrap hp W (f j))
        (FragWord.Word.cat (m.weak hp) (m.R.word ((layout W).pre d 0))
        (FragName.Templates.wrap hp W (f k)))))) →
      Available hp (g.labels hp) E q a (print hp f ((eq2 d i j k).subst (pass W 0))) := by
  obtain ⟨E,r⟩ := forward hp W i (raw2 d j k) C
  exact ⟨E,fun {_ _ _ _ _} c hf hc hs e => r c hf hc hs (e.trans (print2 hp _ _ _ h _ _).symm)⟩

theorem available3 (W : List Nat) (d : Tok) (h : (slots d).length = 3)
    (i j k l : P) (C : Nat) :
    ∃ E, ∀ {m : Model T} {g : Syntax m} {q a : m.R.Word} {f : P → m.R.Word},
      Closed hp g → (∀ i, g.form (f i)) →
      (∀ i, (m.stream hp).clean (f i)) →
      (∀ i, m.M.le (f i).scale (power m.R (FragModal.Replay.weight m a) (C+1))) →
      FragName.Templates.wrap hp W (f i) = (FragWord.Word.cat (m.weak hp) (m.R.word ((layout W).header d))
        (FragWord.Word.cat (m.weak hp) (m.R.word ((layout W).pre d 2))
        (FragWord.Word.cat (m.weak hp) (FragName.Templates.wrap hp W (f j))
        (FragWord.Word.cat (m.weak hp) (m.R.word ((layout W).pre d 1))
        (FragWord.Word.cat (m.weak hp) (FragName.Templates.wrap hp W (f k))
        (FragWord.Word.cat (m.weak hp) (m.R.word ((layout W).pre d 0))
        (FragName.Templates.wrap hp W (f l)))))))) →
      Available hp (g.labels hp) E q a (print hp f ((eq3 d i j k l).subst (pass W 0))) := by
  obtain ⟨E,r⟩ := forward hp W i (raw3 d j k l) C
  exact ⟨E,fun {_ _ _ _ _} c hf hc hs e => r c hf hc hs (e.trans (print3 hp _ _ _ h _ _ _).symm)⟩

end SIT.FragNodeEquation

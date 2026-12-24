import Bridge.NodeLayout
import Bridge.Literal

/-!
# Constructor equations for axiom premises

Each equation expresses the elimination direction of a literal
constructor graph. Its arguments name predicate letters.
-/
namespace SIT.Sharp.Recast.Node
variable [View]
open Form Words
variable {P : Type}

noncomputable def raw1 (d : Tok) (j : P) :=
  ex 2 (conj (ctor1 d).body.embed (hole j 2))

noncomputable def raw2 (d : Tok) (j k : P) :=
  ex 2 (ex 3 (conj (ctor d).body.embed (conj (hole j 2) (hole k 3))))

noncomputable def raw3 (d : Tok) (j k l : P) :=
  ex 2 (ex 3 (ex 4 (conj (ctor3 d).body.embed
    (conj (hole j 2) (conj (hole k 3) (hole l 4))))))

noncomputable def eq1 (d : Tok) (i j : P) := all 0 (imp (hole i 0) (raw1 d j))
noncomputable def eq2 (d : Tok) (i j k : P) := all 0 (imp (hole i 0) (raw2 d j k))
noncomputable def eq3 (d : Tok) (i j k l : P) := all 0 (imp (hole i 0) (raw3 d j k l))

open Form Words FragModal FragModal.Model FragModal.Replay FragCalc FragCalc.Stable
open FragCheck.Pattern
open QNames (headers)
open FragScan.Grammar (slots)


section ModelPrint
variable {T : Theory} {m : Model T} {W : List Nat} (hp : T.HasWords)
local infixr:70 " ⋄ " => FragWord.Word.cat (m.laws hp)

omit [View] in
theorem print_wrap (W : List Nat) (f : P → m.R.Word) (A : Form P) :
    print hp f ((fol P).prefix W A) = m.R.word (headers W) ⋄ print hp f A := by
  induction W with
  | nil =>
    change print hp f A = (m.wordStream hp).empty ⋄ print hp f A
    exact ((m.wordStream hp).leftId _).symm
  | cons i is ih =>
    change print hp f (.all i ((fol P).prefix is A)) = _
    rw [print,ih,headers,literal_cons hp .all (varWord i ++ headers is),literal_append hp,FragWord.Word.cat_assoc,FragWord.Word.cat_assoc]

omit [View] in
theorem print_pass (W : List Nat) (f : P → m.R.Word) (i : P) :
    print hp f (SIT.pass W 0 i 0) = m.R.word (headers W) ⋄ f i :=
  print_wrap hp W f (hole i 0)

noncomputable def wrapped (W : List Nat) (A : Form P) :=
  (fol P).prefix W (A.subst (SIT.pass W 0))

omit [View] in
private theorem av : m.R.word [.all,.v,.imp] =
    m.R.word [.all] ⋄ m.R.word (varWord 0) ⋄ m.R.word [.imp] :=
  (FragWord.word_append m.R (m.laws hp) [.all] [.v,.imp]).trans
    (congrArg (FragWord.Word.cat (m.laws hp) (m.R.word [.all])) (FragWord.word_append m.R (m.laws hp) [.v] [.imp]))

omit [View] in
private theorem na : m.R.word [.neg,.all] = m.R.word [.neg] ⋄ m.R.word [.all] :=
  FragWord.word_append m.R (m.laws hp) [.neg] [.all]

omit [View] in
private theorem ni : m.R.word [.neg,.imp] = m.R.word [.neg] ⋄ m.R.word [.imp] :=
  FragWord.word_append m.R (m.laws hp) [.neg] [.imp]

omit [View] in
private theorem pass_at (W : List Nat) (i : P) (t : Nat) (h : t ≠ 0) :
    SIT.pass W 0 i t = all 0 (imp (Form.eq 0 t) (SIT.pass W 0 i 0)) := by
  unfold SIT.pass Logic.slot Logic.atVar
  rw [if_neg h,if_pos rfl]
  rfl

theorem print1 (W : List Nat) (f : P → m.R.Word) (d : Tok)
    (h : (slots d).length = 1) (j : P) :
    print hp f (wrapped W (raw1 d j)) = m.R.word ((layout W).header d) ⋄
      m.R.word ((layout W).pre d 0) ⋄ (m.R.word (headers W) ⋄ f j) := by
  rw [wrapped,print_wrap hp]
  have hd : (layout W).header d = headers W ++ binder 2 ++
      ([.neg,.imp] ++ word (ctor1 d).body ++ [.neg]) := by
    change header _ _ = _
    rw [header,h]
  have h₁ : (layout W).pre d 0 = [.all,.v,.imp] ++ word (Form.eq 0 2) := by
    change pre _ _ = _
    rw [pre,h]
    rfl
  simp only [raw1,ex,conj,subst,subst_embed,pass_at W j 2 (by decide),hd,h₁,
    binder,literal_append hp,na hp,ni hp,av hp,FragWord.Word.cat_assoc,print,print_embed,Form.eq,word,print_pass hp]

theorem print2 (W : List Nat) (f : P → m.R.Word) (d : Tok)
    (h : (slots d).length = 2) (j k : P) :
    print hp f (wrapped W (raw2 d j k)) = m.R.word ((layout W).header d) ⋄
      m.R.word ((layout W).pre d 1) ⋄ (m.R.word (headers W) ⋄ f j) ⋄
      m.R.word ((layout W).pre d 0) ⋄ (m.R.word (headers W) ⋄ f k) := by
  rw [wrapped,print_wrap hp]
  have hd : (layout W).header d = headers W ++ binder 2 ++
      (binder 3 ++ [.neg,.imp] ++ word (ctor d).body ++ [.neg]) := by
    change header _ _ = _
    rw [header,h]
  have h₁ : (layout W).pre d 1 = [.neg,.imp] ++ [.all,.v,.imp] ++ word (Form.eq 0 2) := by
    change pre _ _ = _
    rw [pre,h]
    rfl
  have h₂ : (layout W).pre d 0 = [.neg] ++ [.all,.v,.imp] ++ word (Form.eq 0 3) := by
    change pre _ _ = _
    rw [pre,h]
    rfl
  simp only [raw2,ex,conj,subst,subst_embed,pass_at W j 2 (by decide),pass_at W k 3 (by decide),
    hd,h₁,h₂,binder,literal_append hp,na hp,ni hp,av hp,FragWord.Word.cat_assoc,print,print_embed,Form.eq,word,print_pass hp]

theorem print3 (W : List Nat) (f : P → m.R.Word) (d : Tok)
    (h : (slots d).length = 3) (j k l : P) :
    print hp f (wrapped W (raw3 d j k l)) = m.R.word ((layout W).header d) ⋄
      m.R.word ((layout W).pre d 2) ⋄ (m.R.word (headers W) ⋄ f j) ⋄
      m.R.word ((layout W).pre d 1) ⋄ (m.R.word (headers W) ⋄ f k) ⋄
      m.R.word ((layout W).pre d 0) ⋄ (m.R.word (headers W) ⋄ f l) := by
  rw [wrapped,print_wrap hp]
  have hd : (layout W).header d = headers W ++ binder 2 ++
      (binder 3 ++ binder 4 ++ [.neg,.imp] ++
        word (ctor3 d).body ++ [.neg]) := by
    change header _ _ = _
    rw [header,h]
  have h₁ : (layout W).pre d 2 = [.neg,.imp] ++ [.all,.v,.imp] ++ word (Form.eq 0 2) := by
    change pre _ _ = _
    rw [pre,h]
    rfl
  have h₂ : (layout W).pre d 1 = [.neg] ++ [.neg,.imp] ++ [.all,.v,.imp] ++
      word (Form.eq 0 3) := by
    change pre _ _ = _
    rw [pre,h]
    rfl
  have h₃ : (layout W).pre d 0 = [.neg] ++ [.all,.v,.imp] ++ word (Form.eq 0 4) := by
    change pre _ _ = _
    rw [pre,h]
    rfl
  simp only [raw3,ex,conj,subst,subst_embed,pass_at W j 2 (by decide),pass_at W k 3 (by decide),
    pass_at W l 4 (by decide),hd,h₁,h₂,h₃,binder,literal_append hp,na hp,ni hp,av hp,FragWord.Word.cat_assoc,
    print,print_embed,Form.eq,word,print_pass hp]


/- The parent formula is printed with a vacuous prefix. This proof
drops the prefix, so the arithmetic equation can be used for a separate
literal axiom application. -/
end ModelPrint
theorem forward (W : List Nat) (i : P) (A : Form P) :
    ∃ ds, ∀ (m : World) (q : m.R.Word) (f : P → m.R.Word),
      Recast.Good q → (∀ i, (Syntax.exam m).form (f i)) →
      (∀ i, m.stream.clean (f i)) →
      (m.R.word (headers W) ⋄ f i) = Syntax.printed f (wrapped W A) →
      m.stream.accept (Recast.labels m) (q ⋄ Syntax.block f ds)
        (Syntax.printed f ((all 0 (imp (hole i 0) A)).subst (SIT.pass W 0))) := by
  have h : Stable Blocks.noInd ([] ++ Blocks.base) (all 0 (imp (wrapped W A) (A.subst (SIT.pass W 0)))) :=
    (Stable.unwrap _ _).gen 0
  obtain ⟨ds,r⟩ := Recast.literal (ps := []) (A := all 0 (imp (wrapped W A) (A.subst (SIT.pass W 0)))) ⟨[],by simp [Blocks.Only],h⟩
  refine ⟨ds,?_⟩
  intro n q f g hf hc e
  have eq : Syntax.printed f (SIT.pass W 0 i 0) = Syntax.printed f (wrapped W A) :=
    (print_pass (m := n.target) hasWords W f i).trans e
  unfold Syntax.printed at eq ⊢
  rw [subst,subst,subst,print,print,eq]
  exact r n q f g hf hc (by simp)

end SIT.Sharp.Recast.Node

import SIT.FragCalcNameTemplates
import SIT.FragModalPrint

/-!
# Literal printing and proof budgets for unary names

A table value stores only the raw body. The fixed prefix is supplied
exactly once by the printer whenever the description is used. The digit
body has a fixed prefix followed by exactly one copy of its input.
-/
namespace SIT.FragName.Templates
open Form Semantics RingOps FragModal FragModal.Model FragModal.Replay
open FragCheck.Pattern FragCheck.Pattern.Printed Words

variable {T : Theory} {m : Model T} {g : Syntax m} (hp : T.Positive)
    {v w a b x y : m.R.Word} {n u : m.D} {W : List Nat}

local infixr:70 " ⋄ " => FragWord.Word.cat (m.weak hp)

def headers : List Nat → List Tok
  | [] => []
  | i::is => .all :: (varWord i ++ headers is)

def part (W : List Nat) (b : Bool) : List Tok :=
  [.neg,.all] ++ varWord 2 ++ [.neg,.neg,.imp] ++
    word (digit b) ++ [.neg,.all] ++ varWord 0 ++ [.imp] ++ word (Form.eq 0 2) ++ headers W

def initialBody := Numeral.num 0 17

noncomputable def nextBody (W : List Nat) (b : Bool) (x : m.R.Word) :=
  print hp (fun _ : Bool => x) ((raw false b).subst (pass W 0))

noncomputable def wrap (W : List Nat) (x : m.R.Word) := m.R.word (headers W) ⋄ x

theorem print_wrap (W : List Nat) (f : Bool → m.R.Word) (A : F) :
    print hp f ((fol Bool).prefix W A) = wrap hp W (print hp f A) := by
  unfold wrap
  induction W with
  | nil =>
    change print hp f A = (m.stream hp).empty ⋄ print hp f A
    exact ((m.stream hp).leftId _).symm
  | cons i is ih =>
    change print hp f (.all i ((fol Bool).prefix is A)) = _
    rw [print,ih,headers,literal_cons hp .all (Words.varWord i ++ headers is),
      literal_append hp,FragWord.Word.cat_assoc,FragWord.Word.cat_assoc]

theorem print_prev (W : List Nat) (f : Bool → m.R.Word) (i : Bool) :
    print hp f (prev W i) = wrap hp W (f i) := print_wrap hp W f _

theorem print_next (W : List Nat) (f : Bool → m.R.Word) (i d : Bool) :
    print hp f ((raw i d).subst (pass W 0)) = m.R.word (part W d) ⋄ f i := by
  have negAll : m.R.word [.neg,.all] = m.R.word [.neg] ⋄ m.R.word [.all] :=
    FragWord.word_append m.R (m.weak hp) [.neg] [.all]
  have cn : m.R.word [.neg,.neg,.imp] = m.R.word [.neg] ⋄ m.R.word [.neg] ⋄ m.R.word [.imp] :=
    (FragWord.word_append m.R (m.weak hp) [.neg] [.neg,.imp]).trans
      (congrArg (FragWord.Word.cat (m.weak hp) (m.R.word [.neg]))
        (FragWord.word_append m.R (m.weak hp) [.neg] [.imp]))
  have hf : pass W 0 i 2 = all 0 (imp (Form.eq 0 2) (prev W i)) := rfl
  simp only [raw,ex,conj,subst,subst_embed,hf,part,literal_append hp.hasWords,negAll,cn,
    FragWord.Word.cat_assoc,print,print_embed,Form.eq,Words.word,print_prev hp,wrap]

theorem nextBody_eq (W : List Nat) (d : Bool) (x : m.R.Word) :
    nextBody hp W d x = m.R.word (part W d) ⋄ x :=
  print_next hp W (fun _ => x) false d

theorem print_body (W : List Nat) (f : Bool → m.R.Word) (i d : Bool) :
    print hp f (body W i d) = wrap hp W (nextBody hp W d (f i)) := by
  rw [body,print_wrap hp,print_next hp,nextBody_eq hp]

noncomputable def line (z : Bool) (x : m.R.Word) :=
  print hp (fun _ : Bool => x) (cert z (arg (.hole false 0)))

theorem print_line (f : Bool → m.R.Word) (z : Bool) (A : F) :
    print hp f (cert z (arg A)) = line hp z (print hp f A) := by
  cases z <;> simp [line,cert,zeroTest,conj,ex,arg,Logic.atVar,fol,print,print_embed,Form.eq]

noncomputable def apartLine (x y : m.R.Word) :=
  print hp (fun i : Bool => if i then y else x) (apart (arg (.hole false 0)) (arg (.hole true 0)))

theorem print_apart (f : Bool → m.R.Word) (A B : F) :
    print hp f (apart (arg A) (arg B)) = apartLine hp (print hp f A) (print hp f B) := rfl

def Ok (g : Syntax m) (x : m.R.Word) := g.form x ∧ (m.stream hp).clean x

def Proof (g : Syntax m) (n : m.D) (x : m.R.Word) :=
  ∃ p : m.R.Word, m.M.le p.scale n ∧ (m.stream hp).accept (g.labels hp) p x

variable {hp}

theorem ok_print {P : Type} (c : Closed hp g) {f : P → m.R.Word} (hf : ∀ i, Ok hp g (f i))
    (A : Form P) : Ok hp g (print hp f A) :=
  ⟨c.print_form (fun i => (hf i).1) _, print_clean (fun i => (hf i).2) _⟩

theorem ok_word (c : Closed hp g) (A : Fm) : Ok hp g (m.R.word (word A)) :=
  ⟨(c.form (m.R.word_code _)).mpr ⟨A,rfl⟩,FragWord.word_clean m.R (m.weak hp) _⟩

theorem Ok.wrap (c : Closed hp g) (h : Ok hp g x) (W : List Nat) :
    Ok hp g (Templates.wrap hp W x) := by
  rw [← print_prev hp W (fun _ => x) false]
  exact ok_print c (fun _ => h) _

theorem Ok.next (c : Closed hp g) (h : Ok hp g x) (W : List Nat) (b : Bool) :
    Ok hp g (nextBody hp W b x) := ok_print c (fun _ => h) _

theorem Ok.line (c : Closed hp g) (h : Ok hp g x) (z : Bool) :
    Ok hp g (Templates.line hp z x) := ok_print c (fun _ => h) _

theorem Ok.apart (c : Closed hp g) (h : Ok hp g x) (k : Ok hp g y) :
    Ok hp g (apartLine hp x y) := by
  apply ok_print c _ _
  intro i
  cases i
  · exact h
  · exact k

theorem Proof.mono (h : Proof hp g n x) (e : m.M.le n u) : Proof hp g u x := by
  obtain ⟨p,hp,t⟩ := h
  exact ⟨p,m.R.trans hp e,t⟩

theorem Proof.mp (h : Proof hp g n (impW hp m a b)) (k : Proof hp g u a) (ok : Ok hp g b) :
    Proof hp g (m.R.mulFn u (m.R.mulFn n n)) b := by
  obtain ⟨p,hpbd,d⟩ := h
  obtain ⟨q,hq,e⟩ := k
  let S := m.stream hp
  refine ⟨_,?_,S.accept_mp (g.labels hp) d e ok.1 ok.2⟩
  have ht : m.M.le (m.R.mulFn b.scale S.sep.scale) n := by
    apply m.R.trans _ hpbd
    obtain ⟨r,_,hr⟩ := d.2.2
    rw [hr]
    apply m.R.mul_le_mul_right
    exact m.R.trans (FragWord.Word.right_le_cat_scale (m.weak hp) a b)
      (m.R.trans (FragWord.Word.right_le_cat_scale (m.weak hp) (m.R.word [.imp]) _)
        (FragWord.Word.right_le_cat_scale (m.weak hp) r _))
  change m.M.le (m.R.mulFn (m.R.mulFn (m.R.mulFn p.scale q.scale) b.scale) S.sep.scale) _
  rw [m.R.mul_assoc _ b.scale,m.R.mul_comm p.scale,m.R.mul_assoc]
  exact m.R.mul_le_mul hq (m.R.mul_le_mul hpbd ht)

theorem Proof.fixed {A : Fm} (h : T.Proves A) :
    ∃ k : Nat, ∀ (m : Model T) (g : Syntax m), Closed hp g →
      Proof hp g (power m.R (m.R.emb 16) k) (m.R.word (Words.word A)) := by
  obtain ⟨p,d⟩ := h
  refine ⟨(Words.proofWord (p ++ [A])).length,fun m g c =>
    ⟨_,lit_bound (m.R.refl (m.R.emb 16)) _,
      good_of_derivation m.R (m.weak hp) (c.toCorrect.labels hp) d,
      FragWord.word_clean m.R (m.weak hp) A,_,FragWord.proof_break m.R (m.weak hp) p,
      word_snoc m.R (m.weak hp) p A⟩⟩

variable (hp)
include hp in
theorem digit_shrink {i : Bool} (h : Word.digitName i v w) (ne : w ≠ m.R.word [.v]) :
    m.M.le (power m.R v.scale 3) (power m.R w.scale 2) := by
  let r := v.nameFactor i
  have hr : m.R.Radix r := FragWord.Word.isName.factor_radix (m.weak hp) h.1 i
  have hr1 : r ≠ m.R.emb 1 := by
    intro e
    have ht := FragWord.Word.digitName.parent_lt (m.weak hp) h ne
    have he : w.code = m.R.mulFn v.code r := h.code
    rw [he,e,m.R.mul_one] at ht
    exact m.R.lt_irrefl _ ht
  have hv : m.M.le v.scale (m.R.mulFn r r) := by
    rw [← show m.R.mulFn v.raw (m.R.emb 16) = v.scale from h.1]
    exact m.R.mul_le_mul (v.raw_le_nameFactor i) (m.R.radix_least hr hr1)
  have hs : w.scale = m.R.mulFn v.scale r := by
    rw [← show m.R.mulFn w.raw (m.R.emb 16) = w.scale from h.2.1,
      ← show m.R.mulFn v.raw (m.R.emb 16) = v.scale from h.1,← h.2.2,m.R.mul_assoc,
      m.R.mul_comm (v.nameFactor i),← m.R.mul_assoc]
  simp only [power,m.R.one_mul,hs]
  rw [← m.R.mul_assoc _ _ r,m.R.mul_assoc v.scale r v.scale,m.R.mul_comm r v.scale,
    ← m.R.mul_assoc,m.R.mul_assoc _ r]
  exact m.R.mul_le_mul_left _ hv

include hp in
theorem parent_scale {i : Bool} (h : Word.digitName i v w) (ne : w ≠ m.R.word [.v]) :
    m.R.LT v.scale w.scale := by
  have hc := FragWord.Word.digitName.parent_lt (m.weak hp) h ne
  intro le
  have hr : m.M.le w.raw v.raw := by
    apply (m.R.mul_le _ _ (m.R.emb 16) (m.R.word [.v]).scale_ne).mp
    rw [show m.R.mulFn w.raw _ = w.scale from h.2.1,show m.R.mulFn v.raw _ = v.scale from h.1]
    exact le
  exact hc (m.R.add_le_add hr le)

variable {hp}

def IsZero (v : m.R.Word) (z : Bool) := (v = m.R.word [.v] ↔ z = true)

theorem flag_exists (v : m.R.Word) : ∃ z, IsZero v z := by
  by_cases h : v = m.R.word [.v]
  · exact ⟨true,by simp [IsZero,h]⟩
  · exact ⟨false,by simp [IsZero,h]⟩

include hp in
theorem IsZero.next {z i : Bool} (hz : IsZero v z) (h : Word.digitName i v w) :
    IsZero w (z && !i) := by
  have d : Word.digitName false (m.R.word [.v]) (m.R.word [.v]) :=
    FragWord.Word.digitName.standard (m.weak hp) m.R false 0
  unfold IsZero
  simp only [Bool.and_eq_true,Bool.not_eq_true']
  constructor
  · rintro rfl
    obtain ⟨e,f⟩ := FragWord.Word.digitName.injective (m.weak hp) h d
    exact ⟨hz.mp e,f⟩
  · rintro ⟨e,rfl⟩
    rw [hz.mpr e] at h
    exact h.unique d

end SIT.FragName.Templates

import SIT.FragCalcNameCompare
import SIT.Names

/-!
# Identification with the standard arithmetic description

A fixed name in the induction frame has a fixed description, independent
of the other input words. For such names a standard Hilbert proof
identifies the unique value with the printed numerical code.
-/
namespace SIT.FragName.Templates
open Form Semantics FragModal FragModal.Model FragModal.Replay
open FragCheck.Pattern Words

variable {T : Theory} {m : Model T} {g : Syntax m} (hp : T.Positive)
    {v w x y t : m.R.Word} {W : List Nat}

def step (W : List Nat) (b : Bool) (A : Fm) :=
  wrapped W (ex 2 (conj (digit b) (atArg A 2)))

def desc (W : List Nat) : Names.Graph → Fm
  | .zero => base W
  | .digit b g => step W b (desc W g)

def headPart (W : List Nat) (b : Bool) : List Tok :=
  headers W ++ [.neg,.all] ++ varWord 2 ++ [.neg,.neg,.imp] ++
    word (digit b) ++ [.neg,.all] ++ varWord 0 ++ [.imp] ++ word (Form.eq 0 2)

theorem word_wrap (W : List Nat) (A : Fm) : word (wrapped W A) = headers W ++ word A := by
  induction W with
  | nil => rfl
  | cons i is ih =>
    change word (all i (wrapped is A)) = _
    simp [word,ih,headers,List.append_assoc]

theorem word_step (W : List Nat) (b : Bool) (A : Fm) :
    word (step W b A) = headPart W b ++ word A := by
  rw [step,word_wrap]
  change headers W ++ word (ex 2 (conj (digit b)
    (all 0 (imp (Form.eq 0 2) A)))) = _
  simp [ex,conj,word,headPart,List.append_assoc]

theorem desc_wf (W : List Nat) (g : Names.Graph) : (desc W g).WF := by
  induction g with
  | zero => exact wrap_wf W (Numeral.wf _ _)
  | digit b g ih =>
    rw [desc,step]
    exact wrap_wf W ⟨digit_wf _,trivial,ih⟩

include hp in
theorem sat_desc (m : Model T) {W : List Nat} (hW : 0 ∉ W) (g : Names.Graph) (σ : Val m.D) :
    m.M.sat σ (desc W g) ↔ σ 0 = m.R.emb (Words.pack (varWord g.index)) := by
  induction g generalizing σ with
  | zero =>
    rw [desc,base]
    exact sat_wrap (m := m) hW (fun σ => m.R.toStandard.num_iff σ 0 17) σ
  | digit b g ih =>
    rw [desc,step]
    apply sat_wrap (m := m) hW
    intro τ
    simp only [Str.sat_ex,Str.sat_conj,sat_arg2 (m := m) ih,sat_digit hp m,
      set_self,set_other (by decide : 0 ≠ 2),exists_eq_right]
    have h := Digit.standard hp m b g.index
    exact ⟨fun d => d.unique hp h,fun e => e.symm ▸ h⟩

def literalStatement (W : List Nat) (i : Nat) : Fm :=
  all 0 (imp (desc W (Names.encode i)) (Numeral.num 0 (pack (varWord i))))

include hp in
theorem literal_provable (hw : 0 ∉ W) (i : Nat) :
    T.Proves (literalStatement W i) := by
  refine (proves_iff (A := literalStatement W i) T ⟨desc_wf _ _,Numeral.wf ..⟩).mpr ?_
  intro m σ
  simp only [literalStatement,Str.sat,sat_desc hp m hw,Names.index_encode,m.R.toStandard.num_iff]
  exact fun _ h => h


theorem wrap_next (W : List Nat) (b : Bool) (x : m.R.Word) :
    wrap hp W (nextBody hp W b x) =
      (m.stream hp).cat (m.R.word (headPart W b)) (wrap hp W x) := by
  change wrap hp W (nextBody hp W b x) =
    FragWord.Word.cat (m.weak hp) _ _
  rw [wrap,nextBody_eq,wrap,← FragWord.Word.cat_assoc,← literal_append hp,
    show headers W ++ part W b = headPart W b ++ headers W by
      simp [part,headPart,List.append_assoc],literal_append hp,FragWord.Word.cat_assoc]

variable {hp}

theorem Trace.standard (i : Nat) (h : Trace hp g W t)
    (ha : (m.stream hp).lookup t (m.R.word (varWord i)) x) :
    wrap hp W x = m.R.word (word (desc W (Names.encode i))) := by
  induction i using Nat.strongRecOn generalizing x with
  | ind i ih =>
    by_cases hi : i = 0
    · subst i
      rw [Names.encode_zero,h.first ha,base_word,desc]
    have hd := FragWord.Word.digitName.standard (m.weak hp) m.R (Names.low i) (i/2)
    rw [Names.low_value,show 2*(i/2) + i%2 = i by omega] at hd
    have hn : m.R.word (varWord i) ≠ m.R.word [.v] := by
      intro he
      have he' := congrArg List.length (m.R.word_inj he)
      simp [varLen] at he'
      exact hi he'
    obtain ⟨v,y,hy,b,d,ex⟩ := h.parent ha hn
    obtain ⟨rfl,rfl⟩ := FragWord.Word.digitName.injective (m.weak hp) d hd
    rw [ex,wrap_next,Names.encode,if_neg hi,desc,ih (i/2) (by omega) hy,
      word_step,literal_append hp]
    rfl

noncomputable def nameLiteral (hp : T.Positive) (i : Nat) (v : m.R.Word) :=
  print hp (fun _ : Unit => v) (all 0 (imp (hole () 0) (Numeral.num 0 (pack (varWord i))).embed))

theorem literal_word (W : List Nat) (i : Nat) :
    nameLiteral (m := m) hp i (m.R.word (word (desc W (Names.encode i)))) =
      m.R.word (word (literalStatement W i)) := by
  rw [nameLiteral,literalStatement,print,print,print,print_embed]
  symm
  rw [word,literal_cons hp,literal_append hp,word,literal_cons hp .imp,literal_append hp]

variable (hp)

theorem literal (hw : 0 ∉ W) (i : Nat) :
    ∃ D, ∀ {m : Model T} {g : Syntax m} {t x : m.R.Word}, Closed hp g → Trace hp g W t →
      (m.stream hp).lookup t (m.R.word (varWord i)) x →
      Proof hp g (power m.R (m.R.word (varWord i)).scale D) (nameLiteral hp i (wrap hp W x)) := by
  obtain ⟨D,hD⟩ := Proof.fixed (hp := hp) (literal_provable hp hw i)
  refine ⟨D,?_⟩
  intro m g t x c h hx
  rw [h.standard i hx,literal_word]
  exact (hD m g c).mono (power_mono (FragWord.Word.var_name (m.weak hp) m.R i).scale_bound _)

end SIT.FragName.Templates

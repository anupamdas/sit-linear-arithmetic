import SIT.NameTrace
import SIT.NameFormulas
import SIT.Names

/-!
# Ordinary arithmetic descriptions of unary variable words

Each digit prefixes a fixed string, including its universal wrapper,
to one occurrence of the preceding description. The final suffix, for
index zero, is the wrapped numeral for the code of the variable token.
The table construction from NameTrace applies without standardness of
the input. The standard instances are identified with actual formulas
and their semantics.
-/
namespace SIT.NameDescriptions

open Semantics Form Scan NameTrace
open Param (Model)
open Words (Tok word varWord)
open NameFormulas (digit name)

def wrap (W : List Nat) (A : Fm) := (fol Empty).prefix W A
def atArg (A : Fm) (i : Nat) := (fol Empty).atVar 0 A i

def base (W : List Nat) := wrap W (Numeral.num 0 17)
noncomputable def step (W : List Nat) (b : Bool) (A : Fm) :=
  wrap W (ex 2 (conj (digit b 2 0) (atArg A 2)))

noncomputable def desc (W : List Nat) : Names.Graph → Fm
  | .zero => base W
  | .digit b g => step W b (desc W g)

def headers : List Nat → List Tok
  | [] => []
  | i::is => .all :: (varWord i ++ headers is)

noncomputable def part (W : List Nat) (b : Bool) : List Tok :=
  headers W ++ [.neg,.all] ++ varWord 2 ++ [.neg,.neg,.imp] ++
    word (digit b 2 0) ++ [.neg,.all] ++ varWord 0 ++ [.imp] ++ word (Form.eq 0 2)

theorem word_wrap (W : List Nat) (A : Fm) : word (wrap W A) = headers W ++ word A := by
  induction W with
  | nil => rfl
  | cons i is ih =>
    change word (all i (wrap is A)) = _
    simp [word,ih,headers,List.append_assoc]

theorem word_step (W : List Nat) (b : Bool) (A : Fm) :
    word (step W b A) = part W b ++ word A := by
  rw [step,word_wrap]
  change headers W ++ word (ex 2 (conj (digit b 2 0)
    (all 0 (imp (Form.eq 0 2) A)))) = _
  simp [ex,conj,word,part,List.append_assoc]

noncomputable def fragments (W : List Nat) : Fragments where
  part := part W
  clean m b := by
    have h := m.R.word_clean m.ind (step W b (base W))
    rw [word_step,m.R.word_append] at h
    rintro ⟨u,v,e⟩
    rw [e] at h
    exact h ⟨u,v ⋄ m.R.word (word (base W)),assoc ..⟩

theorem step_len (W : List Nat) (b : Bool) (A : Fm) :
    (step W b A).len = (part W b).length + A.len := by
  rw [← Words.word_length,word_step,List.length_append,Words.word_length]

def measure (W : List Nat) (p : Nat) := (base W).len + p
noncomputable def cost (W : List Nat) := measure W (fragments W).width

theorem desc_len (W : List Nat) (g : Names.Graph) :
    (desc W g).len ≤ cost W * g.flat.length := by
  induction g with
  | zero =>
    change (base W).len ≤ cost W * 1
    rw [Nat.mul_one]
    exact Nat.le_add_right ..
  | digit b g ih =>
    rw [desc,step_len,Names.Graph.flat,List.length_cons,Nat.mul_succ]
    have h : (part W b).length ≤ cost W := by
      apply Nat.le_trans _ (Nat.le_add_left _ _)
      cases b
      · exact Nat.le_max_left ..
      · exact Nat.le_max_right ..
    omega

theorem desc_log (W : List Nat) (i : Nat) :
    (desc W (Names.encode i)).len ≤ cost W * (i.log2+2) :=
  Nat.le_trans (desc_len W _) (Nat.mul_le_mul_left _ (Names.flat_length i))

theorem wrap_wf (W : List Nat) {A : Fm} (ha : A.WF) : (wrap W A).WF := by
  induction W with
  | nil => exact ha
  | cons _ _ ih => exact ih

theorem wrap_fresh (W : List Nat) {A : Fm} {j : Nat} (ha : A.Fresh j) :
    (wrap W A).Fresh j := by
  induction W with
  | nil => exact ha
  | cons _ _ ih => exact Or.inr ih

theorem desc_wf (W : List Nat) (g : Names.Graph) : (desc W g).WF := by
  induction g with
  | zero => exact wrap_wf W (Numeral.wf _ _)
  | digit b g ih =>
    rw [desc,step]
    exact wrap_wf W ⟨NameFormulas.digit_wf ..,trivial,ih⟩

theorem desc_fresh (W : List Nat) (g : Names.Graph) {j : Nat} (hj : j ≠ 0) :
    (desc W g).Fresh j := by
  induction g with
  | zero => exact wrap_fresh W (Numeral.fresh _ hj)
  | digit b g ih =>
    rw [desc,step]
    apply wrap_fresh
    by_cases h : j = 2
    · exact Or.inl h
    exact Or.inr ⟨NameFormulas.digit_fresh _ h hj,
      Or.inr ⟨by change j ∉ (Atom.eq 0 2).vars; simp [Form.eq,Fresh,Atom.vars,hj,h],ih⟩⟩

theorem sat_wrap {W : List Nat} (hW : 0 ∉ W) {A : Fm} {m : Model} {v : m.D}
    (h : ∀ σ, m.M.sat σ A ↔ σ 0 = v) (σ : Val m.D) :
    m.M.sat σ (wrap W A) ↔ σ 0 = v := by
  induction W generalizing σ with
  | nil => exact h σ
  | cons i is ih =>
    simp only [List.mem_cons,not_or] at hW
    change m.M.sat σ (all i (wrap is A)) ↔ _
    rw [Str.sat]
    simp only [ih hW.2,set_other hW.1]
    exact ⟨fun h' => h' v,fun e _ => e⟩

theorem sat_arg2 {A : Fm} {m : Model} {v : m.D}
    (h : ∀ σ, m.M.sat σ A ↔ σ 0 = v) (σ : Val m.D) :
    m.M.sat σ (atArg A 2) ↔ σ 2 = v := by
  change m.M.sat σ (all 0 (imp (Form.eq 0 2) A)) ↔ _
  simp [Str.sat,Form.eq,Str.atomic,h]

theorem sat_desc (m : Model) {W : List Nat} (hW : 0 ∉ W) (g : Names.Graph) (σ : Val m.D) :
    m.M.sat σ (desc W g) ↔ σ 0 = m.R.emb (Words.pack (varWord g.index)) := by
  induction g generalizing σ with
  | zero =>
    rw [desc,base]
    exact sat_wrap (m := m) hW (fun σ => m.R.toStandard.num_iff σ 0 17) σ
  | digit b g ih =>
    rw [desc,step]
    apply sat_wrap (m := m) hW
    intro τ
    simp only [Str.sat_ex,Str.sat_conj,sat_arg2 (m := m) ih,NameFormulas.sat_digit m,
      set_self,set_other (by decide : 0 ≠ 2),exists_eq_right]
    have h := NameFormulas.Digit.standard m b g.index
    exact ⟨fun d => d.unique h,fun e => e.symm ▸ h⟩

end SIT.NameDescriptions

namespace SIT.NameDescriptions
open Semantics Form Scan NameTrace
open Param (Model)
open Words (word varWord)

variable {m : Model} {n l : m.D} {v w x y : m.R.Word} {b : Bool} {W : List Nat}

/-- Bounded table test for a name paired with its arithmetic description. -/
def Describes (W : List Nat) (n : m.D) (v x : m.R.Word) :=
  ∃ u, Graph (fragments W) n v u ∧ u ⋄ m.R.word (word (base W)) = x

open UniformB in
theorem describes_def {Γ : Param.Ctx} {v x : Param.WFun Γ} {n : Param.Fun Γ}
    (W : List Nat) (c : Constants Γ) (hn : Num Γ n) (hv : WNum Γ v) (hx : WNum Γ x) :
    Pred Γ (fun m i => Describes W (n m i) (v m i) (x m i)) := by
  refine Pred.congr (Pred.exWord c hx.scale
    (p := fun m i u => Graph (fragments W) (n m i) (v m i) u ∧
      u ⋄ m.R.word (word (base W)) = x m i) ?_) ?_
  · intro Δ r e u hu
    have k := c.lift e
    exact (graph_def _ k (hn.lift e) (hv.lift e) hu).and
      ((WordGraph.cat k hu.graph (WordGraph.word k (word (base W)))).test
        (r := fun _ i => i) ⟨fun _ h => h,fun h => h⟩ (hx.lift e))
  · intro m i
    exact ⟨fun ⟨u,_,h⟩ => ⟨u,h⟩,
      fun ⟨u,h,e⟩ => ⟨u,by rw [← e]; exact RingOps.Word.left_le_cat_scale m.ind _ _,h,e⟩⟩

theorem Describes.total (W : List Nat) (hv : v.isName) :
    ∃ x, Describes W (limit (fragments W) v) v x := by
  obtain ⟨u,hu⟩ := Graph.total (fragments W) hv
  exact ⟨_,u,hu,rfl⟩

theorem Describes.unique (h : Describes W n v x) (k : Describes W l v y) : x = y := by
  obtain ⟨_,ha,rfl⟩ := h
  obtain ⟨_,hb,rfl⟩ := k
  rw [ha.unique hb]

theorem Describes.mono (h : Describes W n v x) (e : m.M.le n l) : Describes W l v x := by
  obtain ⟨u,hu,rfl⟩ := h
  exact ⟨u,hu.mono e,rfl⟩

theorem Describes.out (h : Describes W n v x) :
    v.isName ∧ (m.R.stream m.ind).clean x ∧ m.M.le x.scale (power m v.scale (cost W)) := by
  obtain ⟨u,hu,rfl⟩ := h
  obtain ⟨hv,hc,hl⟩ := hu.out
  refine ⟨hv,(m.R.stream m.ind).clean_cat hc (m.R.word_clean m.ind _),?_⟩
  rw [scaleJoin,m.R.mul_comm,cost,measure,power_add]
  have hp := power_mono hv.scale_bound (base W).len
  rw [power_emb] at hp
  rw [m.R.word_scale,Header.scale,Words.word_length]
  exact m.R.mul_le_mul hp (m.R.trans hl (power_mono (m.R.le_of_lt v.small) _))

theorem Describes.zero (h : Describes W n (m.R.word [.v]) x) :
    x = m.R.word (word (base W)) := by
  obtain ⟨_,hu,rfl⟩ := h
  rw [hu.zero,leftId]

theorem Describes.digit (h : Describes W n v x) (f : Describes W l w y)
    (hd : RingOps.Word.digitName b v w) (hw : w ≠ m.R.word [.v]) :
    y = m.R.word (part W b) ⋄ x := by
  obtain ⟨_,hu,rfl⟩ := h
  obtain ⟨_,hz,rfl⟩ := f
  rw [hu.digit hz hd hw,assoc]
  rfl

theorem Describes.standard (i : Nat) (h : Describes W n (m.R.word (varWord i)) x) :
    x = m.R.word (word (desc W (Names.encode i))) := by
  induction i using Nat.strongRecOn generalizing n x with
  | ind i ih =>
    by_cases hi : i = 0
    · subst i
      rw [Names.encode_zero]
      exact h.zero
    obtain ⟨y,hy⟩ := Describes.total W (RingOps.Word.var_name m.ind m.R (i/2))
    have hd := RingOps.Word.digitName.standard m.ind m.R (Names.low i) (i/2)
    rw [Names.low_value,show 2*(i/2) + i%2 = i by omega] at hd
    have hn : m.R.word (varWord i) ≠ m.R.word [.v] := by
      intro he
      have he' := congrArg List.length (m.R.word_inj he)
      simp [varLen] at he'
      exact hi he'
    rw [hy.digit h hd hn,Names.encode,if_neg hi,ih (i/2) (by omega) hy,desc,
      word_step,m.R.word_append]

end SIT.NameDescriptions

namespace SIT.NameDescriptions
open Semantics Form
open Param (Model)

noncomputable def certified (A : Fm) :=
  conj (ex 0 A) (all 0 (imp A (conj (NameFormulas.name 0)
    (all 2 (imp (atArg A 2) (Form.eq 0 2))))))

def separate (A B : Fm) :=
  all 0 (all 2 (imp A (imp (atArg B 2) (neg (Form.eq 0 2)))))

variable {W : List Nat}

/-- Existence, functionality and the variable test for any fixed description. -/
theorem certify (hW : 0 ∉ W) (g : Names.Graph) :
    Provable Arithmetic.base (certified (desc W g)) := by
  have hw := desc_wf W g
  refine Canon.complete ⟨hw,hw,NameFormulas.name_wf 0,⟨trivial,hw⟩,trivial⟩ ?_
  intro D nd M hb hi σ
  let m : Model := ⟨D,M,ringOps hb,hi⟩
  change m.M.sat σ (certified (desc W g))
  simp only [certified,Str.sat_conj,Str.sat_ex,Str.sat,sat_desc m hW,
    sat_arg2 (m := m) (sat_desc m hW g),NameFormulas.sat_name m,
    set_self,set_other (by decide : 0 ≠ 2),Form.eq,Str.atomic]
  exact ⟨⟨_,rfl⟩,fun a e => ⟨e.symm ▸ NameFormulas.IsName.standard m g.index,
    fun d f => e.trans f.symm⟩⟩

theorem distinct (hW : 0 ∉ W) {g f : Names.Graph} (h : g.index ≠ f.index) :
    Provable Arithmetic.base (separate (desc W g) (desc W f)) := by
  refine Canon.complete ⟨desc_wf W g,⟨trivial,desc_wf W f⟩,trivial⟩ ?_
  intro D nd M hb hi σ
  let m : Model := ⟨D,M,ringOps hb,hi⟩
  change m.M.sat σ (separate (desc W g) (desc W f))
  simp only [separate,Str.sat,sat_desc m hW,sat_arg2 (m := m) (sat_desc m hW f),
    set_self,set_other (by decide : 0 ≠ 2),Form.eq,Str.atomic]
  intro a d e r eq
  have t := Words.pack_inj (m.R.inj (e.symm.trans (eq.trans r)))
  have l := congrArg List.length t
  simp [varLen] at l
  exact h l

end SIT.NameDescriptions

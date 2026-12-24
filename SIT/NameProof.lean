import SIT.NameTemplates
import SIT.ModelBlocks
import SIT.LiftSetup

/-!
# Internal proof budgets for name certificates

Each transition adjoins a fixed template and one MP line. A parent
name has at most two thirds of the child's printed length at every
nonzero step. This also covers the transition from index zero to one.
-/
namespace SIT.NameTemplates
open Form Semantics.RingOps Scan OrdinaryH Stable NameDescriptions
open Param (Model)
open Scan.Grammar (counts)
open ModelSchema.Printed (impW)
variable {m : Model} {v w a b x y : m.R.Word} {n u : m.D} {W : List Nat}

def Proof (n : m.D) (x : m.R.Word) :=
  ∃ p : m.R.Word, m.M.le p.scale n ∧ (m.R.stream m.ind).accept (labels m) p x

theorem Proof.mono (h : Proof n x) (e : m.M.le n u) : Proof u x := by
  obtain ⟨p,hp,t⟩ := h
  exact ⟨p,m.R.trans hp e,t⟩

theorem Proof.mp (h : Proof n (impW m a b)) (g : Proof u a) :
    Proof (m.R.mulFn u (m.R.mulFn n n)) b := by
  obtain ⟨p,hp,d⟩ := h
  obtain ⟨q,hq,e⟩ := g
  let S := m.R.stream m.ind
  have hf : counts.form m b := consequent
    (UniformB.Proves.form (L := labels) ⟨p,d⟩) (UniformB.Proves.form (L := labels) ⟨q,e⟩)
  refine ⟨_,?_,S.accept_mp (labels m) d e hf hf.1.1.clean⟩
  have ht : m.M.le (m.R.mulFn b.scale S.sep.scale) n := by
    apply m.R.trans _ hp
    obtain ⟨r,_,hr⟩ := d.2.2
    rw [hr]
    apply m.R.mul_le_mul_right
    exact m.R.trans (Word.right_le_cat_scale m.ind a b)
      (m.R.trans (Word.right_le_cat_scale m.ind (m.R.word [.imp]) _)
        (Word.right_le_cat_scale m.ind r _))
  change m.M.le (m.R.mulFn (m.R.mulFn (m.R.mulFn p.scale q.scale) b.scale) S.sep.scale) _
  rw [m.R.mul_assoc _ b.scale,m.R.mul_comm p.scale,m.R.mul_assoc]
  exact m.R.mul_le_mul hq (m.R.mul_le_mul hp ht)

theorem Proof.fixed {A : Fm} (h : Provable Arithmetic.base A) :
    ∃ k : Nat, ∀ m : Model,
      Proof (power m (m.R.emb 16) k) (m.R.word (Words.word A)) := by
  obtain ⟨p,d⟩ := h
  refine ⟨(Words.proofWord (p ++ [A])).length,fun m =>
    ⟨_,lit_bound (m.R.refl (m.R.emb 16)) _,m.R.good_of_derivation m.ind (anchors m) d,
      m.R.word_clean m.ind A,_,m.R.proof_break m.ind p,m.R.word_snoc m.ind p A⟩⟩

theorem digit_shrink {i : Bool} (h : Word.digitName i v w) (ne : w ≠ m.R.word [.v]) :
    m.M.le (power m v.scale 3) (power m w.scale 2) := by
  let r := v.nameFactor i
  have hr : m.R.Radix r := h.1.factor_radix m.ind i
  have hr1 : r ≠ m.R.emb 1 := by
    intro e
    have ht := h.parent_lt m.ind ne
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

theorem proof_step {C : Nat} {i : Bool} (h : Word.digitName i v w) (ne : w ≠ m.R.word [.v])
    (e : Proof (power m w.scale C) (impW m a b))
    (d : Proof (power m v.scale (3*(C+C))) a) :
    Proof (power m w.scale (3*(C+C))) b := by
  have hp := power_mono (digit_shrink h ne) (C+C)
  rw [compound,compound] at hp
  apply (e.mp d).mono
  have eq : 3*(C+C) = 2*(C+C)+(C+C) := by omega
  rw [← power_add,eq,power_add m w.scale (2*(C+C))]
  rw [eq] at hp
  exact m.R.mul_le_mul_right _ hp

end SIT.NameTemplates

namespace SIT.NameTemplates
open Form Semantics.RingOps Scan OrdinaryH Stable NameDescriptions
open Param (Model)
open Scan.Grammar (counts)
open ModelSchema.Printed (impW)
variable {m : Model} {v w a b x y : m.R.Word} {n u : m.D} {W : List Nat}

def IsZero (v : m.R.Word) (z : Bool) := (v = m.R.word [.v] ↔ z = true)

theorem flag_exists (v : m.R.Word) : ∃ z, IsZero v z := by
  by_cases h : v = m.R.word [.v]
  · exact ⟨true,by simp [IsZero,h]⟩
  · exact ⟨false,by simp [IsZero,h]⟩

theorem IsZero.next {z i : Bool} (hz : IsZero v z) (h : Word.digitName i v w) :
    IsZero w (z && !i) := by
  have d : Word.digitName false (m.R.word [.v]) (m.R.word [.v]) :=
    Word.digitName.standard m.ind m.R false 0
  unfold IsZero
  simp only [Bool.and_eq_true,Bool.not_eq_true']
  constructor
  · rintro rfl
    obtain ⟨e,f⟩ := h.injective m.ind d
    exact ⟨hz.mp e,f⟩
  · rintro ⟨e,rfl⟩
    rw [hz.mpr e] at h
    exact h.unique d

theorem unwrapped (h : Describes W n v x) :
    ∃ y : m.R.Word, counts.form m y ∧ m.M.le y.scale x.scale ∧
      x = m.R.word (headers W) ⋄ y := by
  suffices ∃ y : m.R.Word, counts.form m y ∧ x = m.R.word (headers W) ⋄ y by
    obtain ⟨y,hy,rfl⟩ := this
    exact ⟨_,hy,Word.right_le_cat_scale m.ind _ _,rfl⟩
  by_cases he : v = m.R.word [.v]
  · subst v
    rw [h.zero,NameDescriptions.base,word_wrap,m.R.word_append m.ind]
    exact ⟨_,counts.form_word _,rfl⟩
  obtain ⟨i,t,y,_,_,hy,rfl⟩ := h.parent he
  refine ⟨_,append_part [] i hy.form,?_⟩
  have e : part W i = headers W ++ part [] i := by simp [part,headers,List.append_assoc]
  rw [e,literal_append,assoc]

theorem print_wrap (W : List Nat) (f : Bool → m.R.Word) (A : F) :
    print f ((fol Bool).prefix W A) = m.R.word (headers W) ⋄ print f A := by
  induction W with
  | nil =>
    change print f A = (m.R.stream m.ind).empty ⋄ print f A
    exact (leftId _).symm
  | cons i is ih =>
    change print f (.all i ((fol Bool).prefix is A)) = _
    rw [print,ih,headers,literal_cons m .all (Words.varWord i ++ headers is),literal_append,assoc,assoc]

theorem print_body (W : List Nat) (f : Bool → m.R.Word) (i d : Bool) :
    print f (body W i d) = m.R.word (part W d) ⋄ print f (prev W i) := by
  rw [body,print_wrap]
  have negAll : m.R.word [.neg,.all] = m.R.word [.neg] ⋄ m.R.word [.all] :=
    m.R.word_append m.ind [.neg] [.all]
  have cn : m.R.word [.neg,.neg,.imp] = m.R.word [.neg] ⋄ m.R.word [.neg] ⋄ m.R.word [.imp] :=
    (m.R.word_append m.ind [.neg] [.neg,.imp]).trans
      (congrArg (join (m.R.word [.neg])) (m.R.word_append m.ind [.neg] [.imp]))
  have hp : pass W 0 i 2 = all 0 (imp (Form.eq 0 2) (prev W i)) := rfl
  simp only [raw,ex,conj,subst,subst_embed,hp,part,literal_append,negAll,cn,assoc,
    print,print_embed,Form.eq,Words.word]

noncomputable def line (z : Bool) (x : m.R.Word) :=
  print (fun _ : Bool => x) (cert z (arg (.hole false 0)))

theorem print_line (f : Bool → m.R.Word) (z : Bool) (A : F) :
    print f (cert z (arg A)) = line z (print f A) := by
  cases z <;> simp [line,cert,zeroTest,conj,ex,arg,Logic.atVar,fol,print,print_embed,Form.eq]

end SIT.NameTemplates

namespace SIT.NameTemplates
open Form Semantics Scan OrdinaryH Stable NameDescriptions
open Param (Model)
open Scan.Grammar (counts)
open ModelSchema.Printed (impW)
variable {m : Model} {v w a b x y : m.R.Word} {n u : m.D} {W : List Nat}

noncomputable def initial (W : List Nat) : Fm :=
  let A := NameDescriptions.base W
  conj (ex 0 A) (all 0 (imp A (conj (NameFormulas.name 0)
    (conj (Numeral.num 0 17) (all 2 (imp (atArg A 2) (Form.eq 0 2)))))))

theorem initial_proof (hW : 0 ∉ W) : Provable Arithmetic.base (initial W) := by
  have hw : (NameDescriptions.base W).WF := wrap_wf W (Numeral.wf ..)
  refine Canon.complete ⟨hw,hw,NameFormulas.name_wf 0,Numeral.wf ..,⟨trivial,hw⟩,trivial⟩ ?_
  intro D nd M hb hi σ
  let m : Model := ⟨D,M,ringOps hb,hi⟩
  have hs (τ : Val m.D) : m.M.sat τ (NameDescriptions.base W) ↔ τ 0 = m.R.emb 17 :=
    sat_wrap (m := m) hW (fun ρ => m.R.toStandard.num_iff ρ 0 17) τ
  change m.M.sat σ (initial W)
  simp only [initial,Str.sat_conj,Str.sat_ex,Str.sat,hs,
    sat_arg2 (m := m) hs,NameFormulas.sat_name m,
    m.R.toStandard.num_iff,set_self,set_other (by decide : 0 ≠ 2),Form.eq,Str.atomic]
  exact ⟨⟨_,rfl⟩,fun a e => ⟨e.symm ▸ (show NameFormulas.IsName m (m.R.emb 17) from
    NameFormulas.IsName.standard m 0),e,fun d f => e.trans f.symm⟩⟩

theorem initial_word (m : Model) (W : List Nat) :
    line true (m.R.word (Words.word (NameDescriptions.base W))) =
      m.R.word (Words.word (initial W)) := by
  have cons (d : Words.Tok) (A : Fm) :
      m.R.word (d :: Words.word A) = m.R.word [d] ⋄ m.R.word (Words.word A) := literal_cons .. 
  have neg (A : Fm) : m.R.word (Words.word A.neg) =
      m.R.word [.neg] ⋄ m.R.word (Words.word A) := cons .. 
  have all (i : Nat) (A : Fm) : m.R.word (Words.word (A.all i)) =
      m.R.word [.all] ⋄ m.R.word (Words.varWord i) ⋄ m.R.word (Words.word A) := by
    rw [Words.word,literal_cons,literal_append]
  have imp (A B : Fm) : m.R.word (Words.word (A.imp B)) =
      m.R.word [.imp] ⋄ m.R.word (Words.word A) ⋄ m.R.word (Words.word B) := by
    rw [Words.word,literal_cons,literal_append]
  simp only [line,cert,zeroTest,initial,ex,conj,arg,Logic.atVar,atArg,fol,print,
    print_embed,if_neg (by decide : 2 ≠ 0),if_true,neg,imp,all]
  rfl

end SIT.NameTemplates

namespace SIT.NameTemplates
open Form Semantics.RingOps Scan OrdinaryH Stable NameDescriptions
open Param (Model)
open Scan.Grammar (counts)
open ModelSchema.Printed (impW)
variable {m : Model} {v w x y : m.R.Word} {n u : m.D} {W : List Nat}

def Library (W : List Nat) :=
  (∀ z b, Stable Arithmetic.base (imp (certified W false z) (advanced W z b))) ∧
  (∀ z, Stable Arithmetic.base
    (imp (certified W false z) (imp (certified W true (!z)) (different W)))) ∧
  (∀ b c, b ≠ c → Stable Arithmetic.base (disjoint W b c)) ∧
  (∀ b, Stable Arithmetic.base (imp (different W) (disjoint W b b)))

private def Ready (A : List Nat → Prop) :=
  ∃ xs : List Nat, ∀ W, 0 ∉ W → (∀ i ∈ xs, i ≠ 0 → i ∈ W) → A W

private theorem Ready.and {A B : List Nat → Prop} (ha : Ready A) (hb : Ready B) :
    Ready (fun W => A W ∧ B W) := by
  obtain ⟨xs,f⟩ := ha
  obtain ⟨ys,g⟩ := hb
  exact ⟨xs ++ ys,fun W hW h =>
    ⟨f W hW (fun i hi => h i (List.mem_append_left _ hi)),
     g W hW (fun i hi => h i (List.mem_append_right _ hi))⟩⟩

private theorem Ready.both {A : List Nat → Bool → Prop}
    (h : ∀ b, Ready (fun W => A W b)) : Ready (fun W => ∀ b, A W b) := by
  obtain ⟨xs,f⟩ := (h false).and (h true)
  refine ⟨xs,?_⟩
  intro W hW hs b
  cases b
  · exact (f W hW hs).1
  · exact (f W hW hs).2

theorem library :
    ∃ xs : List Nat, ∀ W, 0 ∉ W → (∀ i ∈ xs, i ≠ 0 → i ∈ W) → Library W := by
  change Ready Library
  unfold Library
  refine Ready.and ?_ (Ready.and ?_ (Ready.and ?_ ?_))
  · apply Ready.both
    intro z
    exact Ready.both (advance_stable z)
  · exact Ready.both opposite_stable
  · apply Ready.both
    intro b
    apply Ready.both
    intro c
    by_cases h : b = c
    · exact ⟨[],fun _ _ _ e => (e h).elim⟩
    obtain ⟨xs,g⟩ := last_stable h
    exact ⟨xs,fun W hW hs _ => g W hW hs⟩
  · exact Ready.both equal_stable

def Fixed (A : F) (k : Nat) :=
  ∀ (m : Model) (v : m.R.Word) (f : Bool → m.R.Word), m.M.le (m.R.emb 16) v.scale →
    (∀ i, counts.form m (f i)) → (∀ i, m.M.le (f i).scale v.scale) →
      Proof (power m v.scale k) (print f A)

theorem Fixed.mono {A : F} {k j : Nat} (h : Fixed A k) (e : k ≤ j) : Fixed A j :=
  fun m v f h16 hf hs => (h m v f h16 hf hs).mono (power_le_power v e)

theorem fixed_bound {A : Bool → Bool → F}
    (h : ∀ z b, Stable Arithmetic.base (A z b)) :
    ∃ k, ∀ z b, Fixed (A z b) k := by
  have g (z b : Bool) : ∃ k, Fixed (A z b) k := by
    obtain ⟨k,e⟩ := (h z b).fits
    exact ⟨k,fun m v f => e m v.scale f⟩
  obtain ⟨k,hk⟩ := g false false
  obtain ⟨l,hl⟩ := g false true
  obtain ⟨p,hp⟩ := g true false
  obtain ⟨q,hq⟩ := g true true
  refine ⟨k+l+p+q,?_⟩
  intro z b
  cases z <;> cases b
  · exact hk.mono (by omega)
  · exact hl.mono (by omega)
  · exact hp.mono (by omega)
  · exact hq.mono (by omega)

def LiftRate (W : List Nat) (D : Nat) :=
  ∀ {m : Model} {v w x y : m.R.Word} {n u : m.D} {z b : Bool},
    Describes W n v x → Describes W u w y → Word.digitName b v w → w ≠ m.R.word [.v] →
    Proof (power m w.scale D) (impW m (line z x) (line (z && !b) y))

theorem lift_rate (h : Library W) : ∃ D, LiftRate W D := by
  obtain ⟨k,hk⟩ := fixed_bound h.1
  refine ⟨(cost W+1)*k,?_⟩
  intro m v w x y n u z b hx hy hd hw
  obtain ⟨r,hr,le,eq⟩ := unwrapped hx
  let a : m.R.Word := ⟨power m w.scale (cost W+1),m.R.emb 0,by
      have hp (j : Nat) : m.R.Radix (power m w.scale j) := by
        induction j with
        | zero => exact m.R.radix_one
        | succ j ih => exact m.R.radix_mul m.ind ih w.radix
      exact hp _,power_pos w _⟩
  have hw' : m.M.le w.scale a.scale := by
    have ht := power_le_power w (show 1 ≤ cost W + 1 by omega)
    rw [power,power,m.R.one_mul] at ht
    exact ht
  have hl : m.M.le v.scale w.scale := (UniformB.code_le_iff v w).mp
    (m.R.le_of_lt (hd.parent_lt m.ind hw)) |>.1
  have ub : m.M.le r.scale a.scale := m.R.trans le (m.R.trans hx.out.2.2
    (m.R.trans (power_mono hl _) (power_le_power w (Nat.le_succ _))))
  have hpr := hk z b m a (fun _ => r) (m.R.trans hd.2.1.scale_bound hw')
    (fun _ => hr) (fun _ => ub)
  change Proof (power m (power m w.scale (cost W+1)) k)
    (impW m (print (fun _ : Bool => r) (certified W false z))
      (print (fun _ : Bool => r) (advanced W z b))) at hpr
  rw [compound,certified,advanced,print_line,print_line,print_body,prev,print_wrap,
    print,← eq,← hx.digit hy hd hw] at hpr
  exact hpr

end SIT.NameTemplates

import SIT.SharpNameRaw

/-!
# Formation of the actual literal name body at rank zero

The word is built first. Attach the three count tapes to that word and
use sharp induction on the number of leading index digits already
examined. Every smaller body is a literal suffix, so the induction asks
about slices of this fixed word only.
-/
namespace SIT.Sharp.Names
open FragName.Templates FragModal Semantics Words Form FragDef
noncomputable section
variable {m : World} {z b r i j a : m.D} {u v w x : m.R.Word} {d : Bool} {W : List Nat}
    {Γ : Ctx m.D} {Z B P I : Fn Γ} {U : WFn m.h Γ}

def Valid (u : m.R.Word) := (Syntax.exam m).form u ∧ m.stream.clean u

theorem Valid.print {P : Type} {f : P → m.R.Word} (h : ∀ i, Valid (f i))
    (A : Form P) : Valid (Syntax.printed f A) :=
  ⟨(Syntax.closed m).print_form (fun i => (h i).1) A,
    FragModal.Model.print_clean (m:=m.target) (hp:=hasWords) (f:=f) (fun i => (h i).2) A⟩

theorem Valid.initial (m : World) : Valid (m.R.word (word initialBody)) :=
  ⟨((Syntax.closed m).form (m.R.word_code _)).mpr ⟨_,rfl⟩,FragWord.word_clean m.R m.ind _⟩

theorem Valid.next (h : Valid u) (W : List Nat) (d : Bool) : Valid (nextWord W d u) := by
  rw [← print_next W (fun _ => u) false]
  exact Valid.print (fun _ => h) _

theorem Valid.wrap (h : Valid u) (W : List Nat) : Valid (wrappedWord W u) := by
  rw [← print_prev W (fun _ => u) false]
  exact Valid.print (fun _ => h) _

theorem Layout.Check.sharp (L : Layout) (hz : Num m.O Γ Z) (hb : Num m.O Γ B)
    (hr : Num m.O Γ P) (hi : Num m.O Γ I) (hw : WordDef m Γ U) :
    Pred m.O Γ (fun y => L.Check m (Z y) (B y) (P y) (I y) (U y)) := by
  obtain ⟨c,hc,cap⟩ := hw.cap
  unfold Check
  apply (ShortSize.defn L m hz hb hr hi hw.size).and
  refine (hc.sharpAll (F:=fun y t => m.R.LT t (offset m (m.h.size (U y))) →
    (Bit m.O (U y).raw t ↔ L.Read m (Z y) (B y) (P y) (I y) t)) ?_).congr ?_
  · intro Δ s e t ht
    exact (((hw.width.lift e).leS ht).neg).imp ((hw.bit e ht).iff
      (Read.defn L m (hz.lift e) (hb.lift e) (hr.lift e) (hi.lift e) ht))
  · intro y
    have bound : m.O.le (offset m (m.h.size (U y))) (m.O.len (U y).code) := by
      change m.M.le _ (m.h.lenOps.len _)
      rw [(size_jump (U y)).code_len (U y)]
      exact m.R.le_add_right _ _
    exact ⟨fun h t ht => h t (m.R.trans ht (m.h.len_mono (cap _))),
      fun h t _ lt => h t (m.R.trans (m.R.le_of_lt lt) bound) lt⟩

private def Mark (W : List Nat) (m : World) (z b r i : m.D) (u : m.R.Word) :=
  (layout W).Check m z b r i (wrappedWord W u)

private def Inv (W : List Nat) (m : World) (z b r i : m.D) (u : m.R.Word) (s : m.D) :=
  ∀ k, m.O.le k (m.O.len i) → m.O.add s k=m.O.len i →
    ∀ v, Inside v u → Mark W m z b r (m.O.msp i k) v → Valid v

private theorem inv_sharp (W : List Nat) (hz : Num m.O Γ Z) (hb : Num m.O Γ B)
    (hr : Num m.O Γ P) (hi : Num m.O Γ I) (hu : Counted m Γ U) {S : Fn Γ} (hs : Num m.O Γ S) :
    Pred m.O Γ (fun y => Inv W m (Z y) (B y) (P y) (I y) (U y) (S y)) := by
  unfold Inv
  apply hi.sharpAll
  intro Δ t e k hk
  apply (((hs.lift e).add hk).eqS (hi.len.lift e)).imp
  apply (hu.lift e).allInside
  intro Θ q f v hv
  have g := e.comp f
  have h := (WordDef.word m Θ (headers W)).cat hv.toWordDef
  exact (Layout.Check.sharp (layout W) (hz.lift g) (hb.lift g) (hr.lift g)
    ((hi.lift g).msp (hk.lift f)) h).imp (hv.form.and hv.toWordDef.clean)

variable (g : Budget.Block m.h (m.O.len z) b r) (le : m.O.le (m.O.len i) b)
include g le

private theorem inv_step (s : m.D) (h : Inv W m z b r i u s) :
    Inv W m z b r i u (m.O.succ s) := by
  intro k hk e v hv hmark
  have up := m.h.discrete.trans (m.h.len_mono (msp_le m.h i k)) le
  have cur : Raw W m z b r (m.O.msp i k) v := (Layout.Check.iff g up).mp hmark
  by_cases ne : m.O.msp i k = m.O.zero
  · rw [ne] at cur up
    rw [cur.unique g up (Raw.start g W)]
    exact Valid.initial m
  have lp := m.h.discrete.trans (m.h.len_mono (msp_le m.h i (m.O.succ k))) le
  obtain ⟨t,ht⟩ := Raw.total g W lp
  obtain ⟨d,hd,_⟩ := reveal m.h (m.O.msp i k) m.O.zero
  have prior := ht
  rw [m.h.toBasic.msp_succ] at prior
  have eq := cur.unique g up (prior.next g ne up hd)
  have sub : Inside t u := by
    rw [eq] at hv
    exact (Inside.right (m.R.word (part W d)) t).trans hv
  have e' : m.O.add s (m.O.succ k)=m.O.len i := by
    rw [Functional.Ops.succ,m.h.discrete.add_comm k,← m.h.discrete.add_assoc]
    exact e
  have le' : m.O.le (m.O.succ k) (m.O.len i) :=
    (m.h.discrete.le_iff ..).mpr ⟨s,(m.h.discrete.add_comm ..).trans e'⟩
  have earlier := h _ le' e' t sub ((Layout.Check.iff g lp).mpr ht)
  rw [eq]
  exact earlier.next W d

theorem Raw.valid (h : Raw W m z b r i u) : Valid u := by
  let S := base m.D
  have hx : S.sat (fun _ => m.O.zero) () := trivial
  apply Counted.withWord (m:=m) hx u
  intro Δ t e τ y hy hu
  have h0 := Ctx.assign (Ctx.assign (Ctx.assign (Ctx.assign hy z) b) r) i
  let Γ := Δ.push.push.push.push
  have hi := Num.last m.O Δ.push.push.push
  have hr := (Num.last m.O Δ.push.push).lift Δ.push.push.push.ext
  have hb := (Num.last m.O Δ.push).lift (Δ.push.push.ext.comp Δ.push.push.push.ext)
  have f := Δ.push.ext.comp (Δ.push.push.ext.comp Δ.push.push.push.ext)
  have hz := (Num.last m.O Δ).lift f
  let F := fun (q : Γ.X) => Inv W m q.1.1.1.2 q.1.1.2 q.1.2 q.2 u
  have hword := hu.lift (Δ.ext.comp f)
  have defn := inv_sharp W (hz.lift Γ.ext) (hb.lift Γ.ext) (hr.lift Γ.ext)
    (hi.lift Γ.ext) (hword.lift Γ.ext) (Num.last m.O Γ)
  have start : Inv W m z b r i u m.O.zero := by
    intro k _ eq x _ hx'
    rw [m.h.discrete.zero_add] at eq
    rw [eq,(msp_cut m.h).mpr (m.h.discrete.refl _)] at hx'
    have lt : m.O.le (m.O.len m.O.zero) b := by rw [m.h.len_zero]; exact m.h.discrete.least _
    have q : Raw W m z b r m.O.zero x := (Layout.Check.iff g lt).mp hx'
    rw [q.unique g lt (Raw.start g W)]
    exact Valid.initial _
  have all : ∀ j, Inv W m z b r i u j := induct m.h (F:=F) h0 defn start (inv_step g le)
  have last := all (m.O.len i) m.O.zero (m.h.discrete.least _) (m.h.discrete.add_zero _)
  rw [m.h.toBasic.msp_zero] at last
  exact last u (Inside.refl _) ((Layout.Check.iff g le).mpr h)

end
end SIT.Sharp.Names

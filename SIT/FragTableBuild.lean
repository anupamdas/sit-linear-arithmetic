import SIT.FragTableCredit

/-!
# Constructing a table in a first-level model

The row and output tests need only be positive. Both signs of the
child relation are used to account for credits. Neither the stage
induction nor a summation principle is an assumption of the result.
-/
namespace SIT.FragTable
open FragDef
noncomputable section
variable {m : Model} {T : Tree} {F : Spec} {Γ : Ctx m.D}
  {p t q a : WFn m.h Γ} {n i : Fn Γ}

structure Spec.Defined (F : Spec) (m : Model) : Prop where
  row : ∀ {Γ : Ctx m.D} {n : Fn Γ} {p r a b : WFn m.h Γ},
    Num m.O Γ n → WNum m.h Γ p → WNum m.h Γ r → WNum m.h Γ a → WNum m.h Γ b →
    Sig m.O Γ (fun x => F.row m (n x) (p x) (r x) (a x) (b x))
  aux : ∀ {Γ : Ctx m.D} {n : Fn Γ} {p t q : WFn m.h Γ},
    Num m.O Γ n → WNum m.h Γ p → WNum m.h Γ t → WNum m.h Γ q →
    Sig m.O Γ (fun x => F.aux m (n x) (p x) (t x) (q x))

theorem Spec.Defined.cost (hf : F.Defined m) (ht : T.Defined m) (d C : Nat) :
    (costed T d C F).Defined m :=
  ⟨hf.row,fun hn hp htab hq => (hf.aux hn hp htab hq).and
    ((ht.credit d C hn hp htab htab).and (ht.credit d C hn hp htab hq))⟩

theorem Tree.Defined.done (ht : T.Defined m) (d : Nat)
    (hn : Num m.O Γ n) (hp : WNum m.h Γ p) (hi : Num m.O Γ i) (ha : WNum m.h Γ a) :
    Both m.O Γ (fun x => FragTable.done T d m (n x) (p x) (i x) (a x)) :=
  (ht.marked hn hp ha (d+1)).and (ha.code.lt m.h hi)

theorem stateSig (ht : T.Defined m) (hf : F.Defined m) (d : Nat)
    (hn : Num m.O Γ n) (hp : WNum m.h Γ p) (hi : Num m.O Γ i)
    (htab : WNum m.h Γ t) (hq : WNum m.h Γ q) :
    Sig m.O Γ (fun x => State T d F m (n x) (p x) (i x) (t x) (q x)) := by
  refine (htab.checked (Nat.le_refl _) (G := fun x => F.row m (n x) (p x))
    (fun {_ _} e {_ _ _} hr ha hb => hf.row (hn.lift e) (hp.lift e) hr ha hb)).and ?_
  refine (htab.allRow (Nat.le_refl _)
    (G := fun x _ a _ => done T d m (n x) (p x) (i x) a)
    (fun {_ _} e {_ _ _} _ ha _ => (ht.done d (hn.lift e) (hp.lift e) (hi.lift e) ha).yes)).and ?_
  refine Sig.and ?_ (hf.aux hn hp htab hq)
  have missing := someInside hp
    (P := fun x a => done T d m (n x) (p x) (i x) a ∧ ¬ ∃ b, m.stream.lookup (t x) a b)
    (fun {_ _} e {_} ha => (ht.done d (hn.lift e) (hp.lift e) (hi.lift e) ha).and
      ((htab.lift e).hasLookup ha (Nat.le_refl _)).neg)
  apply missing.no.congr
  intro x
  exact ⟨fun h a g => Classical.byContradiction (fun k => h ⟨a,Tree.marked_inside g.1,g,k⟩),
    fun h ⟨a,_,g,k⟩ => k (h a g)⟩

theorem stageSig (ht : T.Defined m) (hf : F.Defined m) (d : Nat)
    (hn : Num m.O Γ n) (hp : WNum m.h Γ p) (hi : Num m.O Γ i) :
    Sig m.O Γ (fun x => stage T d F m (n x) (p x) (i x)) := by
  unfold stage
  apply hn.exWord m.h (Nat.le_refl _)
  intro Δ r e t htab
  apply (hn.lift e).exWord m.h (Nat.le_refl _)
  intro Θ s g q hq
  have k := e.comp g
  exact stateSig ht hf d (hn.lift k) (hp.lift k) (hi.lift k) (htab.lift g) hq

theorem stages (ht : T.Defined m) (hf : F.Defined m) (d : Nat) (n : m.D) (p : m.R.Word) :
    Induct m (stage T d F m n p) := by
  let g : Ctx m.D := ⟨Unit,0,fun _ _ => True,fun _ _ _ _ => trivial⟩
  have z : g.sat (fun _ => m.O.zero) () := trivial
  have h := Ctx.addSat z n
  have hn := Num.param g m.O n
  apply Ctx.withWord (H := m.h) h p
  intro Δ r e τ y hy hp start step
  apply FragDef.induct m.h (Nat.le_refl _) (F := fun _ j => stage T d F m n p j) hy
    (stageSig ht hf d (hn.lift (e.comp Δ.ext)) (hp.lift Δ.ext) (Num.last m.O Δ))
  · rw [m.h.emb_zero] at start
    exact start
  · intro j hj
    have k := step j hj
    rw [m.h.add_eq,m.h.emb_one] at k
    exact k

/-- Certified, simultaneous, polynomially bounded construction in
arbitrary first-level models. Only the local obligations are inputs. -/
theorem build {d C : Nat} {n : m.D} {p : m.R.Word}
    (ht : T.Defined m) (hf : F.Defined m) (budget : m.M.le (cap d C m p) n)
    (init : F.aux m n p m.stream.empty m.stream.empty)
    (localStep : LocalStep T d C F m n p) :
    let S := m.stream
    ∃ t : m.R.Word, m.M.le t.scale n ∧ ∃ q : m.R.Word, m.M.le q.scale n ∧
      S.checked (F.row m n p) t ∧ (∀ a, T.marked m n p (d+1) a ↔ ∃ b, S.lookup t a b) ∧
      F.aux m n p t q :=
  build_bounded (stages ht (hf.cost ht d C) d n p) budget init localStep
end
end SIT.FragTable

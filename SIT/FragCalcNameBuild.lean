import SIT.FragCalcNameTrace

/-!
# Positive definition, totality and uniqueness of name traces

For a fixed trace, universal quantification over its rows is a sharp scan.
During construction the trace itself is a bounded existential witness.
Descent on names is justified by the positive sharp induction lemmas.
-/
namespace SIT.FragName.Templates
open FragDef Semantics FragModal FragModal.Replay FragBuss FragCheck.Pattern
variable {D : Type} {R : Ops D} {i : Nat} {H : R.Models i} {Γ : Ctx D}
    {T : Theory} {baseAx : R.graphs.Models T.axioms} {schemaAx : FragCalc.Induction T.allowed R.graphs}
    {pos : T.Positive} {g : Syntax (Model.ofBuss (T := T) H baseAx schemaAx)} {r t v x : WFn H Γ} (hi : 1 ≤ i)
    {σ : Val D} {u : Γ.X} {W : List Nat}

include hi in
theorem print_num {P : Type} {f : Γ.X → P → H.ring.Word}
    (hf : ∀ a, WNum H Γ (fun x => f x a)) (A : Form P) :
    WNum H Γ (fun x => Model.print (m := (Model.ofBuss (T := T) H baseAx schemaAx)) pos (f x) A) := by
  induction A with
  | hole a _ => exact hf a
  | atom a => exact .word H Γ (Words.atomWord a)
  | neg _ h => exact (WNum.word H Γ [.neg]).cat h hi
  | imp _ _ a b => exact (WNum.word H Γ [.imp]).cat (a.cat b hi) hi
  | iff _ _ a b => exact (WNum.word H Γ [.iff]).cat (a.cat b hi) hi
  | all i _ h => exact (WNum.word H Γ [.all]).cat ((WNum.word H Γ (Words.varWord i)).cat h hi) hi
  | bd i j _ h =>
    exact (WNum.word H Γ [.bd]).cat ((WNum.word H Γ (Words.varWord i)).cat
      ((WNum.word H Γ (Words.varWord j)).cat h hi) hi) hi

include hi in
theorem follows_def (W : List Nat) (hr : WNum H Γ r) (hv : WNum H Γ v) (hx : WNum H Γ x) :
    Both R Γ (fun j => Follows (m := (Model.ofBuss (T := T) H baseAx schemaAx)) pos W (r j) (v j) (x j)) := by
  let F (j : Γ.X) (a b : H.ring.Word) (d : Bool) :=
    RingOps.Word.digitName d a (v j) ∧ x j = nextBody (m := (Model.ofBuss (T := T) H baseAx schemaAx)) pos W d b
  refine (hr.eachRow hi (G := fun j _ a b => ¬ (F j a b false ∨ F j a b true)) ?_).neg.congr ?_
  · intro Δ s e q a b _ ha hb
    have part (d : Bool) : Both R Δ (fun j => F (s j) (a j) (b j) d) :=
      (ha.digitName (hv.lift e) d).and ((hx.lift e).eq
        (print_num (pos := pos) (baseAx := baseAx) (schemaAx := schemaAx) (f := fun j (_ : Bool) => b j) hi (fun _ => hb)
          ((raw false d).subst (pass W 0))))
    exact ((part false).or (part true)).neg
  · intro j
    constructor
    · intro n
      apply Classical.byContradiction
      intro h
      apply n
      rintro q a b hq (hd|hd)
      · exact h ⟨a,b,⟨q,hq⟩,false,hd⟩
      · exact h ⟨a,b,⟨q,hq⟩,true,hd⟩
    · rintro ⟨a,b,⟨q,hq⟩,d,hd⟩ n
      apply n q a b hq
      cases d
      · exact Or.inl hd
      · exact Or.inr hd

include hi in
theorem trace_sig (W : List Nat) (hl : LabelSig H Γ (g.labels pos)) (ht : WNum H Γ t) :
    Sig R Γ (fun j => Trace pos g W (t j)) := by
  apply ht.checked hi (G := fun _ => Row pos g W)
  intro Δ s e r a b hr ha hb
  have zero := ha.eq (WNum.word H Δ [.v])
  have init := hb.eq (WNum.word H Δ (Words.word initialBody))
  have size := hb.scale.le (ha.scale.power H (budget W))
  have src := (zero.and init).or (zero.neg.and (follows_def (pos := pos) (baseAx := baseAx) (schemaAx := schemaAx) hi W hr ha hb))
  exact ha.isName.yes.and ((hl.form e hb).and (size.yes.and src.yes))

include hi in
theorem built_sig (W : List Nat) (hl : LabelSig H Γ (g.labels pos)) (hv : WNum H Γ v) :
    Sig R Γ (fun j => Built pos g W (v j)) := by
  unfold Built
  apply (hv.scale.power H (storage W)).exWord H hi
  intro Δ s e t ht
  refine (trace_sig hi W (hl.lift e) ht).and (Sig.and ?_ (ht.hasLookup (hv.lift e) hi).yes)
  apply ht.allRow hi
  intro Θ z f r a b _ ha _
  exact (ha.scale.le (hv.scale.lift (e.comp f))).yes

include hi in
theorem build (W : List Nat) (c : Closed pos g)
    (hl : LabelSig H Γ (g.labels pos)) (hu : Γ.sat σ u)
    (a : H.ring.Word) (ha : a.isName) : Built pos g W a := by
  apply Ctx.withWord (H := H) hu a
  intro Δ s e τ z hz w
  refine w.inductName hi hz (P := fun _ => Built pos g W) ?_ ?_ ha
  · intro Θ y f b hb
    exact built_sig hi W (hl.lift (e.comp f)) hb
  intro b hb _ ih
  by_cases h : b = H.ring.word [.v]
  · rw [h]
    exact built_start c W
  obtain ⟨v,d,hd⟩ := FragWord.Word.isName.parent (H.ind.weak hi) hb
  exact built_step c hd h (ih v hd.1 (parent_scale pos hd h))

theorem unique (hu : Γ.sat σ u) {p q a b d : H.ring.Word}
    (h : Trace pos g W p) (k : Trace pos g W q)
    (hp : (stream H hi).lookup p a b) (hq : (stream H hi).lookup q a d) : b = d := by
  let S := stream H hi
  let P (a : H.ring.Word) := ∀ b, S.lookup p a b → ∀ d, S.lookup q a d → b = d
  apply Ctx.withWord (H := H) hu p
  intro Δ _ _ τ z hz wp
  apply Ctx.withWord (H := H) hz q
  intro Θ s e ρ y hy wq
  apply Ctx.withWord (H := H) hy a
  intro Λ t f π x hx wa
  refine wa.inductName hi hx (P := fun _ => P) ?_ ?_ (h.out hp).1 b hp d hq
  · intro Ξ r l v hv
    apply (wp.lift (e.comp (f.comp l))).allLookup hv hi
    intro Ω j m b hb
    apply (wq.lift (f.comp (l.comp m))).allLookup (hv.lift m) hi
    intro Φ n o d hd
    exact ((hb.lift o).eq hd).yes
  intro v _ _ ih x hx y hy
  by_cases ne : v = H.ring.word [.v]
  · subst v
    exact (h.first hx).trans (k.first hy).symm
  obtain ⟨r,X,hr,i,di,ex⟩ := h.parent hx ne
  obtain ⟨s,Y,hs,j,dj,ey⟩ := k.parent hy ne
  obtain ⟨rfl,rfl⟩ := FragWord.Word.digitName.injective (H.ind.weak hi).laws di dj
  have eq := ih r di.1 (parent_scale pos di ne) X hr Y hs
  rw [ex,ey,eq]

end SIT.FragName.Templates

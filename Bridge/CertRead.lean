import Bridge.CertArgs

/-! # Sharp simultaneous access to the three local operand positions -/
namespace SIT.Sharp.Recast.CertTape.Local
variable [View]
open FragDef FragLengthGraph Grammar Words Node
open Recast.Names (wrappedWord)
open Node.Plain (J need wordOf)
open FragCheck.Pattern (Occurs)
noncomputable section
variable {m : World} {p : m.R.Word} {d : Nat} {W : List Nat}
    {u : Build.Data p d W} {t : Tok} {Γ : Ctx m.D}
    {B : WFn m.h Γ} {x f : Γ.X → Triple m}

private def one (u : Build.Data p d W) (B : m.R.Word) (t : Tok) (j : J)
    (a v : m.R.Word) := Occurs m.stream a B ∧ link u (kind t j) a v

private theorem readOne (hr : u.Readers Γ) (hb : Counted m Γ B) (t : Tok) (j : J)
    {F : Γ.X → m.R.Word → m.R.Word → Prop}
    (hF : ∀ {Δ : Ctx m.D} {s : Δ.X → Γ.X}, Ext Δ Γ s →
      ∀ {a v : WFn m.h Δ}, Counted m Δ a → WordDef m Δ v →
        Pred m.O Δ (fun y => F (s y) (a y) (v y))) :
    Pred m.O Γ (fun y => ∃ a v, one u (B y) t j a v ∧ F y a v) := by
  refine (hb.factor (P := fun y a => ∃ v, link u (kind t j) a v ∧ F y a v) ?_).congr ?_
  · intro Δ s e a ha
    apply Build.input_def (N := fun _ => fun x v => u.name x (wrappedWord W v))
      (T := fun _ => fun x v => u.get x (wrappedWord W v)) (Build.Binds.raw (m := m) (Γ := Δ) (N := fun _ => u.name) (hr.lift e).name W)
      (Build.Binds.raw (m := m) (Γ := Δ) (N := fun _ => u.get) (hr.lift e).get W) (kind t j) ha
      (G := fun y v => F (s y) (a y) v)
    intro Θ _ g v hv
    exact hF (e.comp g) (ha.lift g) hv
  · intro y
    exact ⟨fun ⟨a,h,v,l,g⟩ => ⟨a,v,⟨h,l⟩,g⟩,fun ⟨a,v,⟨h,l⟩,g⟩ => ⟨a,h,v,l,g⟩⟩

omit [View] in
theorem tripleEta (x : Triple m) : triple (x 0) (x 1) (x 2) = x := by
  funext i
  rcases ix i with rfl|rfl|rfl <;> rfl

omit [View] in
private theorem pad_def (t : Tok) (hx : ∀ i, WordDef m Γ (fun y => x y i)) :
    Pred m.O Γ (fun y => pad t (x y)) := by
  have g (i : J) : Pred m.O Γ (fun y => (slots t).length ≤ i.val → x y i = x y 0) := by
    by_cases h : (slots t).length ≤ i.val
    · exact ((hx i).eq (hx 0)).congr (by simp [h])
    · exact ((hx i).eq (hx i)).congr (by simp [h])
  refine ((g 0).and ((g 1).and (g 2))).congr ?_
  intro y
  refine ⟨fun ⟨a,b,c⟩ i => ?_,fun h => ⟨h 0,h 1,h 2⟩⟩
  rcases ix i with rfl|rfl|rfl <;> assumption

omit [View] in
theorem wordOf_def (t : Tok) (hx : ∀ i, WordDef m Γ (fun y => x y i)) :
    WordDef m Γ (fun y => wordOf t (x y)) := by
  apply (WordDef.word m Γ [t]).cat
  unfold Plain.payload
  generalize (slots t).length = k
  cases k with
  | zero => exact (hx 0).cat ((hx 1).cat (hx 2))
  | succ k =>
    cases k with
    | zero => exact hx 0
    | succ k =>
      cases k
      · exact (hx 0).cat (hx 1)
      · exact (hx 0).cat ((hx 1).cat (hx 2))

theorem Args.bind (hr : u.Readers Γ) (hb : Counted m Γ B)
    {F : Γ.X → Tok → Triple m → Triple m → Prop}
    (hF : ∀ t ∈ formTags, ∀ {Δ : Ctx m.D} {s : Δ.X → Γ.X}, Ext Δ Γ s →
      ∀ {a v : Δ.X → Triple m}, (∀ j, Counted m Δ (fun y => a y j)) →
        (∀ j, WordDef m Δ (fun y => v y j)) → Pred m.O Δ (fun y => F (s y) t (a y) (v y))) :
    Pred m.O Γ (fun y => ∃ t a v, Args u (B y) t a v ∧ F y t a v) := by
  let scope := fun y t a v => B y = wordOf t a ∧ Local.pad t a ∧ F y t a v
  let pick := fun y t =>
    ∃ a v, one u (B y) t 0 a v ∧ ∃ b w, one u (B y) t 1 b w ∧
      ∃ c r, one u (B y) t 2 c r ∧ scope y t (triple a b c) (triple v w r)
  refine (Counted.anyTag (m:=m) formTags (P := fun y t => t ∈ formTags ∧ pick y t) ?_).congr ?_
  · intro t
    by_cases tag : t ∈ formTags
    · refine Pred.congr (P := fun y => pick y t) ?_ (by simp [tag])
      apply readOne hr hb t 0 (F := fun y a v =>
        ∃ b w, one u (B y) t 1 b w ∧ ∃ c r, one u (B y) t 2 c r ∧
          scope y t (triple a b c) (triple v w r))
      intro Δ s e a v ha hv
      apply readOne (hr.lift e) (hb.lift e) t 1 (F := fun y b w =>
        ∃ c r, one u (B (s y)) t 2 c r ∧
          scope (s y) t (triple (a y) b c) (triple (v y) w r))
      intro Θ l h b w hb' hw
      apply readOne (hr.lift (e.comp h)) (hb.lift (e.comp h)) t 2
        (F := fun y c r => scope (s (l y)) t (triple (a (l y)) (b y) c) (triple (v (l y)) (w y) r))
      intro Ξ j z c r hc hr'
      let A := fun y => triple (a (l (j y))) (b (j y)) (c y)
      let V := fun y => triple (v (l (j y))) (w (j y)) (r y)
      have hA (i : J) : Counted m Ξ (fun y => A y i) := by
        rcases ix i with rfl|rfl|rfl
        · exact ha.lift (h.comp z)
        · exact hb'.lift z
        · exact hc
      have hV (i : J) : WordDef m Ξ (fun y => V y i) := by
        rcases ix i with rfl|rfl|rfl
        · exact hv.lift (h.comp z)
        · exact hw.lift z
        · exact hr'
      let g := e.comp (h.comp z)
      exact ((hb.toWordDef.lift g).eq (wordOf_def (x := A) t (fun i => (hA i).toWordDef))).and
        ((pad_def (x := A) t (fun i => (hA i).toWordDef)).and (hF t tag g (a := A) (v := V) hA hV))
    · exact ((hb.toWordDef.eq hb.toWordDef).neg.congr (by simp [tag]))
  · intro y
    constructor
    · rintro ⟨t,tag,_,a,v,h,b,w,g,c,r,k,e,l,z⟩
      refine ⟨_,_,_,⟨tag,e,l,?_⟩,z⟩
      intro i
      rcases ix i with rfl|rfl|rfl
      · exact h.2
      · exact g.2
      · exact k.2
    · rintro ⟨t,x,f,h,g⟩
      have k (i : J) : one u (B y) t i (x i) (f i) := ⟨h.occurs i,h.2.2.2 i⟩
      refine ⟨_,h.1,h.1,_,_,k 0,_,_,k 1,_,_,k 2,?_⟩
      rw [tripleEta,tripleEta]
      exact ⟨h.2.1,h.2.2.1,g⟩

end
end SIT.Sharp.Recast.CertTape.Local

import Bridge.BuildDef

/-! # Concrete sharp evaluation of the second tape rule -/
namespace SIT.Sharp.Recast.Build
open FragDef FragLengthGraph Slots
open FragNode (Layout)
noncomputable section
variable {m : World} {Γ : Ctx m.D} {N : Γ.X → Map m}
    {p a : WFn m.h Γ} {z t Z c w i : Fn Γ}

theorem cells_def (d : Nat) (hp : Counted m Γ p) :
    Num m.O Γ (fun x => cells (p x) d) :=
  (Num.emb m.h Γ (paths m d).length).mul hp.size

theorem scan_def (d : Nat) (hp : Counted m Γ p)
    (hz : Num m.O Γ z) (ht : Num m.O Γ t) :
    RuleDef m.O Γ (fun x => scan m (cells (p x) d) (t x) (z x)) :=
  fun {_ _} e {_ _} => Cell.definable (hz.lift e) (Num.emb m.h _ 16)
    ((cells_def d hp).succ.lift e) (ht.lift e)

theorem at_def (d : Nat) (hp : Counted m Γ p)
    (hz : Num m.O Γ z) (ht : Num m.O Γ t) :
    QuadDef m.O Γ (fun x => At (p x) d (z x) (t x)) :=
  Queue.Slot.defn (K := fun y => lengths m (slots (p y) d))
    (L := fun y => letters m (slots (p y) d))
    (W := fun x => scan m (cells (p x) d) (t x) (z x))
    hz (Num.emb m.h Γ 16) (cells_def d hp) (lengths_def (paths m d) hp)
      (letters_def (paths m d) hp) (scan_def d hp hz ht)

theorem slots_def (d : Nat) (hp : Counted m Γ p)
    (hi : Num m.O Γ i) (ha : WordDef m Γ a) :
    Pred m.O Γ (fun y => slots (p y) d (i y) (a y)) := by
  refine (Key.scan (paths m d) hp (Num.zero m.O Γ) hi
    (F := fun y v => v = a y) (fun {_ _} f {_} h => h.eq (ha.lift f))).congr ?_
  intro y
  exact ⟨fun ⟨_,key,e⟩ => e ▸ key,fun h => ⟨_,h,rfl⟩⟩

theorem Lookup.bind (d : Nat) (hp : Counted m Γ p)
    (hz : Num m.O Γ z) (ht : Num m.O Γ t) (hZ : Num m.O Γ Z)
    (hc : Num m.O Γ c) (hw : Num m.O Γ w) (ha : WordDef m Γ a)
    {G : Γ.X → m.R.Word → Prop} (hG : OnWords m Γ G) :
    Pred m.O Γ (fun y => ∃ v, Lookup (p y) d (z y) (t y) (Z y) (c y) (w y) (a y) v ∧ G y v) := by
  let F := fun y i => slots (p y) d i (a y) ∧
    ∃ s, m.O.le s (m.O.len (z y)) ∧ ∃ q, m.O.le q (m.O.len (z y)) ∧
      At (p y) d (z y) (t y) i (m.h.size (a y)) s q ∧
      ∃ v, Here (p y) d (Z y) (c y) (w y) s (m.h.size (a y)) v ∧ G y v
  refine (hz.sharpEx (F := F) ?_).congr ?_
  · intro Δ r e i hi
    apply (slots_def d (hp.lift e) hi (ha.lift e)).and
    apply (hz.lift e).sharpEx
    intro Θ s f u hu
    apply (hz.lift (e.comp f)).sharpEx
    intro Ξ t g q hq
    let l := f.comp g
    let b := e.comp l
    apply (at_def d hp hz ht b (hi.lift l) (ha.size.lift b) (hu.lift g) hq).and
    exact CellWord.bind (m := m) (hZ.lift b) (Num.emb m.h Ξ 16)
      ((hc.mul (cells_def d hp).succ).lift b) (hw.lift b)
      ((hc.lift b).mul (hu.lift g)) ((hc.mul ha.size.succ).lift b)
      (F := fun y => G (r (s (t y)))) (fun {_ _} v {_} => hG (b.comp v))
  · intro y
    constructor
    · rintro ⟨i,bi,h,s,bs,q,bq,t,v,r,g⟩
      exact ⟨_,⟨i,bi,h,s,bs,q,bq,t,r⟩,g⟩
    · rintro ⟨v,⟨i,bi,h,s,bs,q,bq,t,r⟩,g⟩
      exact ⟨_,bi,h,_,bs,_,bq,t,v,r,g⟩

theorem Lookup.binds (d : Nat) (hp : Counted m Γ p)
    (hz : Num m.O Γ z) (ht : Num m.O Γ t) (hZ : Num m.O Γ Z)
    (hc : Num m.O Γ c) (hw : Num m.O Γ w) :
    Binds m Γ (fun y => Lookup (p y) d (z y) (t y) (Z y) (c y) (w y)) := by
  intro Δ r e a ha G hG
  exact Lookup.bind d (hp.lift e) (hz.lift e) (ht.lift e) (hZ.lift e) (hc.lift e)
    (hw.lift e) ha (G := G) hG

/-- The input factor witnessing a key inherits the three counting readers
of the given input. The variable output word only needs its bit reader. -/
theorem make_def (L : Layout) (d : Nat) (hN : Binds m Γ N) (hp : Counted m Γ p)
    (hz : Num m.O Γ z) (ht : Num m.O Γ t) (hZ : Num m.O Γ Z) (hc : Num m.O Γ c) :
    Queue.BuildDef m Γ (fun y => make L (N y) (p y) d (z y) (t y) (Z y) (c y)) := by
  intro Δ r e i b w hi hb hw G hG
  let F := fun y B => slots (p (r y)) d (i y) B ∧ m.h.size B = b y ∧
    ∃ v, body L (N (r y)) (Lookup (p (r y)) d (z (r y)) (t (r y)) (Z (r y)) (c (r y)) (w y))
      (Mark.marked lengthF (p (r y)) d) B v ∧ G y v
  refine ((hp.lift e).factor (P := F) ?_).congr ?_
  · intro Θ s f B hB
    let l := e.comp f
    apply (slots_def d (hp.lift l) (hi.lift f) hB.toWordDef).and
    apply (hB.size.eqS (hb.lift f)).and
    exact body_def L (N := fun y => N (r (s y)))
      (T := fun y => Lookup (p (r (s y))) d (z (r (s y))) (t (r (s y)))
        (Z (r (s y))) (c (r (s y))) (w (s y))) (hN.lift l)
      (Lookup.binds d (hp.lift l) (hz.lift l) (ht.lift l) (hZ.lift l) (hc.lift l) (hw.lift f))
      hB (M := fun y => Mark.marked lengthF (p (r (s y))) d)
      (Mark.marked_def lengthF d (hp.lift l) hB.toWordDef)
      (G := fun y => G (s y)) (fun {_ _} g {_} => hG (f.comp g))
  · intro y
    constructor
    · rintro ⟨B,_,key,len,v,h,g⟩
      exact ⟨v,⟨B,key,len,h⟩,g⟩
    · rintro ⟨v,⟨B,key,len,h⟩,g⟩
      have inside : FragCheck.Pattern.Occurs m.stream B (p (r y)) :=
        Mark.base_inside (represented.mp (show ∃ j, slots (p (r y)) d j B from ⟨_,key⟩))
      exact ⟨_,inside,key,len,v,h,g⟩

theorem ok_def (L : Layout) (d : Nat) (hN : Binds m Γ N) (hp : Counted m Γ p)
    (hz : Num m.O Γ z) (ht : Num m.O Γ t) (hZ : Num m.O Γ Z) (hc : Num m.O Γ c) :
    Queue.OkDef m Γ (fun y => ok L (N y) (p y) d (z y) (t y) (Z y) (c y)) := by
  intro Δ r e i b w v hi hb hw hv
  apply Pred.and
  · refine (make_def L d hN hp hz ht hZ hc e hi hb hw (G := fun y u => u = v y)
      (fun {_ _} f {_} h => h.eq (hv.lift f))).congr ?_
    intro y
    exact ⟨fun ⟨_,h,eq⟩ => eq ▸ h,fun h => ⟨_,h,rfl⟩⟩
  · exact hv.size.leS ((hc.lift e).mul hb)

end
end SIT.Sharp.Recast.Build

import SIT.SharpIntervalChecker

/-!
# Sharp induction through the lines of a fixed ordinary word

First split off the last complete line by maximizing the preceding
boundary. Then choose a shortest counterexample among complete prefixes.
The predicates are tested with the original word and tapes fixed.
-/
namespace SIT.Sharp
open Semantics FragBuss FragDef
variable {m : World} {p q a : m.R.Word}

theorem push_longer (p a : m.R.Word) : m.R.LT (m.h.size p) (m.h.size (m.stream.push p a)) := by
  apply (m.R.lt_iff ..).mpr
  change m.M.le _ (m.h.size ((p ⋄ a) ⋄ m.R.word [.sep]))
  rw [size_cat,size_cat,size_token]
  exact (m.R.add_le ..).mpr (m.R.le_add_right ..)

private theorem last_break (w : m.R.Word) :
    ∃ q a, w = q ⋄ a ∧ m.stream.breakAt q ∧ m.stream.clean a := by
  have e0 : (base m.D).sat (fun _ => m.O.zero) () := trivial
  apply Ctx.withWord (H := m.h) e0 w
  intro Γ r _ σ x hx hw
  let P (i : m.D) := ∃ q a, w = q ⋄ a ∧ m.stream.breakAt q ∧ m.h.size q = i
  have d : Pred m.O Γ.push (fun y => P y.2) := by
    apply ((WordDef.ofNum (m := m) hw).lift Γ.ext).cut (F := fun (y : Γ.push.X) q _ =>
      m.stream.breakAt q ∧ m.h.size q = y.2)
    intro Δ t f q a hq _
    exact hq.breakAt.and (hq.size.eqS ((Num.last m.O Γ).lift f))
  have start : P m.O.zero :=
    ⟨m.stream.empty,w,(leftId w).symm,.inl rfl,(size_empty m).trans m.h.emb_zero⟩
  obtain ⟨k,_,⟨q,a,e,hq,l⟩,max⟩ :=
    greatest m.h (F := fun _ => P) hx d (size_bound w) ⟨_,m.h.discrete.least _,start⟩
  refine ⟨q,a,e,hq,?_⟩
  rintro ⟨b,c,h⟩
  have f : w = m.stream.push q b ⋄ c := by
    rw [e,h]
    change q ⋄ (b ⋄ m.stream.sep) ⋄ c = ((q ⋄ b) ⋄ m.stream.sep) ⋄ c
    simp only [assoc]
  have le := (size_le (m.stream.push q b) w).mpr (Pref.le ⟨c,f⟩)
  exact max _ le (l ▸ push_longer q b) ⟨_,_,f,.inr ⟨_,rfl⟩,rfl⟩

theorem last_line (endAt : m.stream.breakAt p) (ne : p ≠ m.stream.empty) :
    ∃ q a, m.stream.breakAt q ∧ m.stream.clean a ∧ p = m.stream.push q a := by
  obtain ⟨w,rfl⟩ := endAt.resolve_left ne
  obtain ⟨q,a,e,hq,ha⟩ := last_break w
  exact ⟨q,a,hq,ha,congrArg (fun z => z ⋄ m.stream.sep) e⟩

variable {Γ : Ctx m.D} {x : Γ.X} {σ : Val m.D} {w : WFn m.h Γ}

theorem line_induct (hx : Γ.sat σ x) (hw : Counted m Γ w)
    {P : Γ.X → m.R.Word → Prop}
    (sharp : ∀ {Δ : Ctx m.D} {r : Δ.X → Γ.X}, Ext Δ Γ r → ∀ {u : WFn m.h Δ},
      Counted m Δ u → Pred m.O Δ (fun y => P (r y) (u y)))
    (start : P x m.stream.empty)
    (step : ∀ q a, m.stream.segment (w x) q a → P x q → P x (m.stream.push q a)) :
    ∀ u, Pref u (w x) → m.stream.breakAt u → P x u := by
  let Bad (y : Γ.X) (i : m.D) := ∃ u v, w y = u ⋄ v ∧
    m.stream.breakAt u ∧ m.h.size u = i ∧ ¬ P y u
  have d : Pred m.O Γ.push (fun y => Bad y.1 y.2) := by
    apply (hw.lift Γ.ext).cut (F := fun (y : Γ.push.X) u _ =>
      m.stream.breakAt u ∧ m.h.size u = y.2 ∧ ¬ P y.1 u)
    intro Δ r e u v hu _
    exact hu.toWordDef.breakAt.and ((hu.size.eqS ((Num.last m.O Γ).lift e)).and
      (sharp (Γ.ext.comp e) hu).neg)
  rintro u ⟨v,e⟩ endAt
  apply Classical.byContradiction
  intro no
  have b : Bad x (m.h.size u) := ⟨u,v,e,endAt,rfl,no⟩
  obtain ⟨i,_,⟨a,c,f,ba,la,na⟩,low⟩ := least m.h (F := Bad) hx d (size_bound u) b
  have ne : a ≠ m.stream.empty := fun h => na (h.symm ▸ start)
  obtain ⟨q,t,hq,ht,eq⟩ := last_line ba ne
  subst a
  apply na
  apply step q t ⟨hq,ht,c,f⟩
  apply Classical.byContradiction
  intro nq
  have l : m.R.LT (m.h.size q) i := la ▸ push_longer q t
  apply low _ l
  refine ⟨q,(t ⋄ m.stream.sep) ⋄ c,?_,hq,rfl,nq⟩
  rw [f]
  change ((q ⋄ t) ⋄ m.stream.sep) ⋄ c = _
  simp only [assoc]

theorem good_by_step (endAt : m.stream.breakAt p)
    (step : ∀ q a, m.stream.segment p q a →
      m.stream.good (m.stream.ok (Matcher.labels Syntax.exam m)) q →
      m.stream.ok (Matcher.labels Syntax.exam m) q a) :
    m.stream.good (m.stream.ok (Matcher.labels Syntax.exam m)) p := by
  have e0 : (base m.D).sat (fun _ => m.O.zero) () := trivial
  apply Counted.withWord (m := m) e0 p
  intro Γ r _ σ x hx hp
  exact line_induct hx hp (P := fun _ => m.stream.good (m.stream.ok (Matcher.labels Syntax.exam m)))
    (fun {_ _} _ {_} h => Syntax.local_good h) m.stream.good_empty
    (fun q a s g => m.stream.good_snoc g s.2.1 (step q a s g)) p (.refl _) endAt

end SIT.Sharp

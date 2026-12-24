import SIT.SharpSlotLetters
import SIT.SharpSlots
import SIT.SharpPaths

/-! # Instantiation of the sorted literal queue on the actual printed lines -/
namespace SIT.Sharp.Slots
noncomputable section
open FragBuss FragDef FragCheck.Pattern Semantics

variable {m : World} {Γ : Ctx m.D} {p : WFn m.h Γ} {s i : Fn Γ}

theorem Key.scan (ls : List (Pick m)) (hp : Counted m Γ p) (hs : Num m.O Γ s) (hi : Num m.O Γ i)
    {F : Γ.X → m.R.Word → Prop}
    (hf : ∀ {Δ : Ctx m.D} {r : Δ.X → Γ.X}, Ext Δ Γ r → ∀ {b : WFn m.h Δ},
      WordDef m Δ b → Pred m.O Δ (fun y => F (r y) (b y))) :
    Pred m.O Γ (fun x => ∃ b, Key (p x) ls (s x) (i x) b ∧ F x b) := by
  induction ls generalizing s with
  | nil =>
    exact (hi.eqS hi).neg.congr (fun _ => by simp [Key])
  | cons u us ih =>
    let G := fun x r a => i x = m.O.add (s x) (m.h.size r) ∧
      ∃ b, Occurs m.stream b a ∧ u.select a b ∧ F x b
    have h : Pred m.O Γ (fun x => ∀ r a, m.stream.segment (p x) r a → ¬ G x r a) := by
      apply hp.eachSegment
      intro Δ f e r a hr ha
      apply Pred.neg
      apply ((hi.lift e).eqS ((hs.lift e).add hr.size)).and
      apply ha.factor
      intro Θ g d b hb
      exact (u.sharp (ha.lift d) hb.toWordDef).and (hf (e.comp d) hb.toWordDef)
    apply (h.neg.or (ih (hs.add hp.size))).congr
    intro x
    constructor
    · rintro (a|⟨b,t,bf⟩)
      · apply Classical.byContradiction
        intro no
        apply a
        rintro r c seg ⟨eq,b,_,sel,bf⟩
        exact no ⟨b,Or.inl ⟨r,c,seg,eq,sel⟩,bf⟩
      · exact ⟨b,Or.inr t,bf⟩
    · rintro ⟨b,(⟨r,a,seg,eq,sel⟩|t),bf⟩
      · exact Or.inl (fun no => no r a seg ⟨eq,b,u.inside sel,sel,bf⟩)
      · exact Or.inr ⟨b,t,bf⟩

theorem lengths_def (ls : List (Pick m)) (hp : Counted m Γ p) :
    RuleDef m.O Γ (fun x => lengths m (Key (p x) ls m.O.zero)) := by
  intro Δ f e i a hi ha
  apply Key.scan ls (hp.lift e) (Num.zero m.O Δ) hi (F := fun x b => m.h.size b = a x)
  exact fun {_ _} g {_} hb => hb.size.eqS (ha.lift g)

theorem letters_def (ls : List (Pick m)) (hp : Counted m Γ p) :
    TransDef m.O Γ (fun x => letters m (Key (p x) ls m.O.zero)) := by
  intro Δ f e i j d hi hj hd
  apply Key.scan ls (hp.lift e) (Num.zero m.O Δ) hi (F := fun x b => Digit m b.raw (j x) (d x))
  exact fun {_ _} g {_} hb => hb.digit (hj.lift g) (hd.lift g)

def region (p : m.R.Word) (ls : List (Pick m)) :=
  m.O.mul (m.R.emb ls.length) (m.h.size p)

theorem source (a : m.R.Word) (ls : List (Pick m)) {z : m.D}
    (cap : m.O.le (m.R.emb 16) (m.O.len z)) (le : m.O.le (region a ls) (m.O.len z)) :
    Queue.RawSource m.O z (m.R.emb 16) (region a ls)
      (lengths m (Key a ls m.O.zero)) (letters m (Key a ls m.O.zero)) := by
  have room {i t j} (f : lengths m (Key a ls m.O.zero) i t) (l : m.O.le j t) :
      ¬m.O.le (region a ls) (m.O.add i j) := by
    obtain ⟨b,h,rfl⟩ := f
    have e := h.upper l
    rwa [limit,m.h.discrete.zero_add] at e
  refine raw (Key := Key a ls m.O.zero) cap (fun {_ _ _} => Key.single) ?_ room ?_
  · intro i t f
    have bound := m.h.discrete.trans ((m.h.discrete.total ..).resolve_right
      (room f (m.h.discrete.refl _))) le
    exact ⟨m.h.discrete.trans (le_add m.h _ _) bound,
      m.h.discrete.trans (le_add m.h _ _) (by rwa [m.h.discrete.add_comm])⟩
  · rintro i a j b k d ⟨B,h,rfl⟩ ⟨C,g,rfl⟩ u v e
    obtain ⟨rfl,rfl,rfl⟩ := h.disjoint g u v e
    exact ⟨rfl,rfl,rfl⟩

def path (m : World) (s : FragTable.Path) : Pick m where
  select := Mark.pick s
  single := Mark.pick_unique
  inside := Mark.pick_inside
  sharp := Mark.pick_def s

def pool (m : World) (d : Nat) := (FragTable.paths d).map (path m)

theorem represented {q b : m.R.Word} {d : Nat} :
    (∃ i, Key q (pool m d) m.O.zero i b) ↔ Mark.base q d b := by
  constructor
  · rintro ⟨i,key⟩
    obtain ⟨u,h,a,⟨r,g⟩,e⟩ := key.reason
    obtain ⟨s,mem,rfl⟩ := List.mem_map.mp h
    exact ⟨s,mem,r,a,g,e⟩
  · rintro ⟨s,h,r,a,g,e⟩
    exact exists_key (u := path m s) (List.mem_map_of_mem h) ⟨r,g⟩ e _
end
end SIT.Sharp.Slots

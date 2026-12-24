import SIT.SharpPaddedSlot
import Bridge.ChronologicalTail

/-!
# Checking the literal blocks on a compacted chronological tape

The certificate prefix is kept separately. Each line owns a range of
padded cells proportional to its printed length, split at an arbitrary
internal boundary between the lift and the cache. The count tape
locates that range in the compacted output.
-/
namespace SIT.Sharp.Recast.Padded
variable [View]
open Sharp.Padded
open FragDef Semantics Chronological Grammar
noncomputable section
variable {m : World} {Γ : Ctx m.D} {p b out r a v q : m.R.Word} {f : Map m}
  {i j n : m.D} {keep : m.D → Prop} {tok C : m.D → m.D → Prop}

def At (b out : m.R.Word) (C : m.D → m.D → Prop) (i : m.D) (q : m.R.Word) :=
  ∃ u v, q = u ⋄ v ∧ u = b ∧ Pref v out ∧ C i (m.h.size v)

omit [View] in
theorem At.front (h : At b out C i q) : Pref b q := by
  obtain ⟨u,v,e,rfl,_⟩ := h
  exact ⟨v,e⟩

omit [View] in
theorem At.pref (h : At b out C i q) : Pref q (b ⋄ out) := by
  obtain ⟨u,v,rfl,rfl,⟨w,rfl⟩,_⟩ := h
  exact ⟨w,(assoc ..).symm⟩

omit [View] in
theorem At.step (h : At b out C i q) (c : Compacted m n keep tok C out)
    (s : Slot m n keep tok i j v) : At b out C j (q ⋄ v) := by
  obtain ⟨u,y,rfl,rfl,pref,st⟩ := h
  exact ⟨_,_,assoc ..,rfl,s.advance c pref st⟩

omit [View] in
theorem At.gap (h : At b out C i q) (c : Compacted m n keep tok C out)
    (s : Slot m n keep tok i j m.stream.empty) : At b out C j q := by
  obtain ⟨u,y,e,rfl,pref,st⟩ := h
  exact ⟨u,y,e,rfl,pref,s.gap c st⟩

def offset (rate : Nat) (r : m.R.Word) := m.O.mul (m.R.emb rate) (m.h.size r)

omit [View] in
theorem located (rate : Nat) (hb : WordDef m Γ (fun _ => b)) (ho : WordDef m Γ (fun _ => out))
    (hc : RuleDef m.O Γ (fun _ => C)) :
    Located m Γ (fun _ r => At b out C (offset rate r)) := by
  intro Δ t e u v hu hv
  apply hv.toWordDef.cut
    (F := fun y a z => a = b ∧ Pref z out ∧ C (offset rate (u y)) (m.h.size z))
  intro Θ s g w z hw hz
  have l := e.comp g
  exact (hw.eq (hb.lift l)).and ((hz.pref (ho.lift l)).and
    (hc l ((Num.emb m.h Θ rate).mul (hu.size.lift g)) hz.size))

omit [View] in
theorem start (rate : Nat) (c : Compacted m n keep tok C out) (h : ValidPrefix b) :
    Checkpoint (b ⋄ out) (At b out C (offset rate m.stream.empty)) := by
  refine ⟨b,⟨out,rfl⟩,h,b,m.stream.empty,(rightId _).symm,rfl,Weight.pref_empty _,?_⟩
  rw [offset,size_empty,m.h.emb_zero,m.h.discrete.mul_zero]
  exact c.rank.zero

/-- One independently checked block, possibly using earlier certificate
lines and a previously lifted line. -/
def Delivers (b : m.R.Word) (prem : m.R.Word → Prop) (x w : m.R.Word) :=
  ∀ q, Pref b q → ValidPrefix q → (∀ y, prem y → m.stream.member q y) →
    m.stream.accept (L m) (q ⋄ w) x

inductive LiftSlot (T : m.D → m.D → m.R.Word → Prop)
    (i j : m.D) (b : m.R.Word) (f : Map m) (r a : m.R.Word) : Prop where
  | ax (h : (L m).ax a) (w : m.R.Word) (s : T i j w)
      (emit : Delivers b (fun _ => False) (f a) w)
  | gen (v y : m.R.Word) (hv : (L m).name v) (hy : m.stream.member r y)
      (e : a = m.R.word [.all] ⋄ v ⋄ y)
      (w : m.R.Word) (s : T i j w) (emit : Delivers b (· = f y) (f a) w)
  | mp (y : m.R.Word) (hy : m.stream.member r y) (hi : m.stream.member r (arrow y a))
      (s : T i j (f a ⋄ m.stream.sep))

structure Partition (p b : m.R.Word) (f : Map m) (rate : Nat)
    (T : m.D → m.D → m.R.Word → Prop) (split : m.R.Word → m.R.Word → m.D) :
    Prop where
  form : ∀ a, m.stream.member p a → tallies.form m (f a)
  lift : ∀ r a, m.stream.segment p r a → m.stream.ok (L m) r a →
    LiftSlot T (offset rate r) (split r a) b f r a
  cache : ∀ r a, m.stream.segment p r a → ∀ x y, m.stream.member p x → m.stream.member p y →
    arrow x y = a → ∃ w, T (split r a) (offset rate (m.stream.push r a)) w ∧
      Delivers b (· = f a) (arrow (f x) (f y)) w
  skip : ∀ r a, m.stream.segment p r a →
    (¬ ∃ x y, m.stream.member p x ∧ m.stream.member p y ∧ arrow x y = a) →
    T (split r a) (offset rate (m.stream.push r a)) m.stream.empty

variable {rate : Nat} {T : m.D → m.D → m.R.Word → Prop} {split : m.R.Word → m.R.Word → m.D}

omit [View] in
theorem Partition.blocks (h : Partition p b f rate T split)
    (copy : ∀ {i j w}, T i j w → Slot m n keep tok i j w)
    (c : Compacted m n keep tok C out) :
    Chronological.Blocks p (b ⋄ out) f (fun u => At b out C (offset rate u))
      (fun u a => At b out C (split u a)) := by
  refine ⟨h.form,?_,?_,?_⟩
  · intro r a q seg atQ good ok
    cases h.lift r a seg ok with
    | ax ha w s emit =>
      have d := emit q atQ.front good (fun _ h => h.elim)
      exact .ax ha ⟨_,atQ.step c (copy s),⟨w,rfl⟩,d.1,m.stream.accept_member _ d⟩
    | gen v y hv hy e w s emit =>
      apply Action.gen v y hv hy e
      intro prev
      have d := emit q atQ.front good (by rintro _ rfl; exact prev)
      exact ⟨_,atQ.step c (copy s),⟨w,rfl⟩,d.1,m.stream.accept_member _ d⟩
    | mp y hy hi s =>
      apply Action.mp y hy hi
      change At b out C _ ((q ⋄ f a) ⋄ m.stream.sep)
      rw [assoc]
      exact atQ.step c (copy s)
  · intro r a u seg atU good lifted x y hx hy e
    obtain ⟨w,s,emit⟩ := h.cache r a seg x y hx hy e
    have d := emit u atU.front good (by rintro _ rfl; exact lifted)
    have next := atU.step c (copy s)
    exact ⟨_,⟨w,rfl⟩,next.pref,next,d.1,m.stream.accept_member _ d⟩
  · intro r a u seg atU _ _ no
    exact ⟨atU.pref,atU.gap c (copy (h.skip r a seg no))⟩

end
end SIT.Sharp.Recast.Padded

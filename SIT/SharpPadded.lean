import SIT.SharpCompact

/-!
# Padded slots and auxiliary parameters for replay

The graph of the ranking and the compacted word are fixed before
starting any induction that verifies the emitted proof. A slot contains
a literal word and trailing padding. Empty slots cause no displacement.
-/
namespace SIT.Sharp
open FragBuss FragDef Semantics
variable {m : World} {Γ : Ctx m.D} {σ : Val m.D} {x : Γ.X}
    {z n : Fn Γ} {P : Γ.X → m.D → Prop} {F : Γ.X → m.D → m.D → Prop}

/-- Expose the actual sharp rank reader and output word as parameters
of a larger context, keeping the original assignment fixed. -/
theorem withCompacted (hx : Γ.sat σ x) (hz : Num m.O Γ z) (hn : Num m.O Γ n)
    (hp : TestDef m.O Γ P) (hf : RuleDef m.O Γ F)
    (small : m.O.le (n x) (m.O.len (z x))) (nz : m.O.len (z x) ≠ m.O.zero)
    (total : Digits m (n x) (P x) (F x)) {Q : Prop}
    (k : ∀ {Δ : Ctx m.D} {r : Δ.X → Γ.X}, Ext Δ Γ r →
      ∀ {τ : Val m.D} {y : Δ.X}, Δ.sat τ y → r y = x →
      ∀ q C, WNum m.h Δ (fun _ => q) → RuleDef m.O Δ (fun _ => C) →
        Compacted m (n x) (P x) (F x) C q → Q) : Q := by
  obtain ⟨q,b,r,t,w,c⟩ := compact (m := m) hx hz hn hp hf small nz total
  let E := fun y : Γ.X => y = x
  let B := Γ.sub E
  have hB : B.sat σ ⟨x,rfl⟩ := hx
  have hP : TestDef m.O B (fun _ => P x) := by
    intro Δ s g i hi
    exact (hp ((Γ.subExt E).comp g) hi).congr (fun y => by
      change P (s y).val (i y) ↔ _
      rw [show (s y).val = x from (s y).property])
  have hZ : Num m.O B (fun _ => z x) :=
    (hz.lift (Γ.subExt E)).congr (fun y => congrArg z y.property)
  apply Ctx.withNum (R := m.O) hB b
  intro Δ e0 e _ _ hy _ hb
  apply Ctx.withNum (R := m.O) hy r
  intro Θ f0 f _ _ hu _ hr
  apply Ctx.withNum (R := m.O) hu t
  intro Ψ g0 g _ _ hv _ ht
  apply Ctx.withNum (R := m.O) hv w
  intro Ω h0 h _ _ hw _ hw'
  let l := g.comp h
  let j := f.comp l
  let a := e.comp j
  have hc : RuleDef m.O Ω (fun _ => Blocks.Reader m.O (z x) b r t w (P x)) :=
    Blocks.Reader.defn (P := fun _ => P x) (hZ.lift a)
      (hb.lift j) (hr.lift l) (ht.lift h) hw' (fun {_ _} v {_} => hP (a.comp v))
  apply Ctx.withWord (H := m.h) hw q
  intro Ξ v0 v _ y hq hq'
  exact k ((Γ.subExt E).comp (a.comp v)) hq (e0 (f0 (g0 (h0 (v0 y))))).property q _
    hq' (hc.lift v) c

namespace Compacted
variable {N i j s : m.D} {keep : m.D → Prop} {tok count : m.D → m.D → Prop}
    {q v : m.R.Word} (c : Compacted m N keep tok count q)
include c

/-- A gap of padding has no effect on the prefix rank. -/
theorem gap (start : count i s) (le : m.O.le i j) (last : m.O.le j N)
    (none : ∀ k, m.O.le i k → m.R.LT k j → ¬ keep k) : count j s := by
  let h := m.h.discrete
  obtain ⟨t,jt⟩ := c.rank.total j last
  have st := c.rank.mono le last start jt
  have ts : m.O.le t s := by
    apply Classical.byContradiction
    intro bad
    have lt := m.R.lt_of_lt_of_le bad (c.rank.mono last (h.refl _) jt c.size)
    obtain ⟨k,lk,p,ks⟩ := c.rank.inverse c.size lt
    have ik : m.O.le i k := Classical.byContradiction fun lt =>
      c.rank.below m.h lt (h.trans le last) p ks start (h.refl _)
    exact none k ik (fun jk => bad (c.rank.mono jk (m.R.le_of_lt lk) jt ks)) p
  exact h.antisymm ts st ▸ jt

/-- A reserved interval [i,j) containing a word followed by padding
becomes exactly that word between the two output ranks. -/
theorem slot (start : count i s) (room : m.O.le (m.O.add i (m.h.size v)) j)
    (last : m.O.le j N)
    (all : ∀ k, m.R.LT k (m.h.size v) → keep (m.O.add i k))
    (print : ∀ k d, m.R.LT k (m.h.size v) → Digit m v.raw k d → tok (m.O.add i k) d)
    (none : ∀ k, m.O.le (m.O.add i (m.h.size v)) k → m.R.LT k j → ¬ keep k) :
    Slice q s v ∧ count j (m.O.add s (m.h.size v)) := by
  have fit := m.h.discrete.trans room last
  have atEnd := c.rank.span start fit all _ (m.h.discrete.refl _)
  exact ⟨c.slice start fit all print,c.gap atEnd room last none⟩

end Compacted
end SIT.Sharp

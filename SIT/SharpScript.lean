import SIT.SharpPaddedSlot
import SIT.SharpSlotLetters

/-!
# Heterogeneous padded proof slots

A script describes reserved intervals [i,j) and their words. Each
interval may have a different capacity. Repeated listings of the same
slot are harmless. No enumeration of all slots or addresses is stored.
-/
namespace SIT.Sharp.Padded
open FragDef Semantics

abbrev Script (m : World) := m.D → m.D → m.R.Word → Prop

def Reader (m : World) (Γ : Ctx m.D) (T : Script m) :=
  ∀ {Δ : Ctx m.D} {f : Δ.X → Γ.X}, Ext Δ Γ f →
    ∀ {F : Δ.X → m.D → m.D → m.R.Word → Prop},
      (∀ {Θ : Ctx m.D} {g : Θ.X → Δ.X}, Ext Θ Δ g →
        ∀ {i j : Fn Θ} {v : WFn m.h Θ}, Num m.O Θ i → Num m.O Θ j → WordDef m Θ v →
          Pred m.O Θ (fun y => F (g y) (i y) (j y) (v y))) →
      Pred m.O Δ (fun y => ∃ i j v, T i j v ∧ F y i j v)

structure Layout (m : World) (n : m.D) (T : Script m) : Prop where
  fits : ∀ {i j v}, T i j v → m.O.le (m.O.add i (m.h.size v)) j
  bound : ∀ {i j v}, T i j v → m.O.le j n
  separate : ∀ {i j v p q u}, T i j v → T p q u →
    m.O.le j p ∨ m.O.le q i ∨ (i = p ∧ j = q ∧ v = u)

variable {m : World} {Γ Δ : Ctx m.D} {σ : Val m.D} {x : Γ.X}
  {T U : Script m} {z n i j k d s : m.D} {v q : m.R.Word}

theorem Reader.lift (h : Reader m Γ T) {f : Δ.X → Γ.X} (e : Ext Δ Γ f) :
    Reader m Δ T := fun {_ _} g => h (e.comp g)

def Keep (m : World) (z : m.D) (T : Script m) (k : m.D) :=
  ∃ i j v, T i j v ∧ ∃ s, m.O.le s (m.O.len z) ∧ m.O.add i s = k ∧ m.R.LT s (m.h.size v)

def Token (m : World) (z : m.D) (T : Script m) (k d : m.D) :=
  ∃ i j v, T i j v ∧ ∃ s, m.O.le s (m.O.len z) ∧ m.O.add i s = k ∧
    m.R.LT s (m.h.size v) ∧ Digit m v.raw s d

theorem Keep.defn (hz : Num m.O Γ (fun _ => z)) (reader : Reader m Γ T) :
    TestDef m.O Γ (fun _ => Keep m z T) := by
  intro Δ _ e k hk
  apply reader e (F := fun y i _ v => ∃ s, m.O.le s (m.O.len z) ∧ m.O.add i s = k y ∧
    m.R.LT s (m.h.size v))
  intro Θ _ g i _ v hi _ hv
  apply (hz.lift (e.comp g)).sharpEx
  intro Ψ _ a s hs
  exact (((hi.lift a).add hs).eqS (hk.lift (g.comp a))).and ((hv.size.lift a).leS hs).neg

theorem Token.defn (hz : Num m.O Γ (fun _ => z)) (reader : Reader m Γ T) :
    RuleDef m.O Γ (fun _ => Token m z T) := by
  intro Δ _ e k d hk hd
  apply reader e (F := fun y i _ v => ∃ s, m.O.le s (m.O.len z) ∧ m.O.add i s = k y ∧
    m.R.LT s (m.h.size v) ∧ Digit m v.raw s (d y))
  intro Θ _ g i _ v hi _ hv
  apply (hz.lift (e.comp g)).sharpEx
  intro Ψ _ a s hs
  exact (((hi.lift a).add hs).eqS (hk.lift (g.comp a))).and
    (((hv.size.lift a).leS hs).neg.and ((hv.lift a).digit hs (hd.lift (g.comp a))))

variable (layout : Layout m n T)
include layout

theorem Layout.inside (h : T i j v) (lt : m.R.LT s (m.h.size v)) :
    m.R.LT (m.O.add i s) j := by
  apply succ_not_le m.h
  rw [Functional.Ops.succ,m.h.discrete.add_assoc]
  exact m.R.trans (add_l m.h i (m.h.discrete.discrete lt)) (layout.fits h)

theorem Layout.pin {p q : m.D} {u : m.R.Word}
    (h : T i j v) (g : T p q u) (lo : m.O.le i k) (hi : m.R.LT k j)
    (lp : m.O.le p k) (hp : m.R.LT k q) : i = p ∧ j = q ∧ v = u :=
  ((layout.separate h g).resolve_left (fun e => hi (m.R.trans e lp))).resolve_left
    (fun e => hp (m.R.trans e lo))

theorem Layout.digits (z : m.D) : Digits m n (Keep m z T) (Token m z T) := by
  rintro k _ ⟨i,j,v,h,s,ss,rfl,lt⟩
  obtain ⟨d,read,bd⟩ := digit_exists m v.raw s
  refine ⟨d,bd,⟨i,j,v,h,s,ss,rfl,lt,read⟩,?_⟩
  rintro e _ ⟨p,q,u,g,t,_,eq,tl,rd⟩
  have lp : m.O.le p (m.O.add i s) := (m.h.discrete.le_iff ..).mpr ⟨t,eq⟩
  have hp : m.R.LT (m.O.add i s) q := eq ▸ layout.inside g tl
  obtain ⟨rfl,rfl,rfl⟩ := layout.pin h g (le_add m.h _ _) (layout.inside h lt) lp hp
  rw [m.h.discrete.add_comm i t,m.h.discrete.add_comm i s] at eq
  cases m.h.discrete.add_cancel eq
  exact rd.unique read

theorem Layout.slot (small : m.O.le n (m.O.len z)) (h : T i j v) :
    Slot m n (Keep m z T) (Token m z T) i j v := by
  have bd {s} (lt : m.R.LT s (m.h.size v)) : m.O.le s (m.O.len z) :=
    m.R.trans (show m.O.le s (m.O.add i s) by rw [m.h.discrete.add_comm]; exact le_add m.h ..)
      (m.R.trans (m.R.le_of_lt (layout.inside h lt)) (m.R.trans (layout.bound h) small))
  refine ⟨layout.fits h,layout.bound h,
    fun _ lt => ⟨i,j,v,h,_,bd lt,rfl,lt⟩,fun _ _ lt rd => ⟨i,j,v,h,_,bd lt,rfl,lt,rd⟩,?_⟩
  rintro k lo hi ⟨p,q,u,g,t,_,rfl,lt⟩
  obtain ⟨rfl,rfl,rfl⟩ := layout.pin h g (m.R.trans (le_add m.h ..) lo) hi
    (le_add m.h ..) (layout.inside g lt)
  rw [m.h.discrete.add_comm i (m.h.size v),m.h.discrete.add_comm i t] at lo
  exact lt ((m.h.discrete.add_le ..).mpr lo)


theorem Layout.extend {b : m.D} (le : m.O.le n b) : Layout m b T :=
  ⟨layout.fits,fun {_ _ _} h => m.R.trans (layout.bound h) le,layout.separate⟩

omit layout
def union (T U : Script m) : Script m := fun i j v => T i j v ∨ U i j v

theorem Reader.join (h : Reader m Γ T) (g : Reader m Γ U) : Reader m Γ (union T U) := by
  intro Δ _ e F f
  refine ((h e (F := F) f).or (g e (F := F) f)).congr ?_
  intro y
  constructor
  · rintro (⟨i,j,v,a,b⟩|⟨i,j,v,a,b⟩)
    · exact ⟨i,j,v,Or.inl a,b⟩
    · exact ⟨i,j,v,Or.inr a,b⟩
  · rintro ⟨i,j,v,a|a,b⟩
    · exact Or.inl ⟨i,j,v,a,b⟩
    · exact Or.inr ⟨i,j,v,a,b⟩

theorem Layout.join (h : Layout m s T) (g : Layout m n U)
    (le : m.O.le s n) (after : ∀ {i j v}, U i j v → m.O.le s i) :
    Layout m n (union T U) := by
  refine ⟨fun {_ _ _} a => a.elim h.fits g.fits,
    fun {_ _ _} a => a.elim (h.extend le).bound g.bound,?_⟩
  intro i j v p q u a b
  rcases a with a|a <;> rcases b with b|b
  · exact h.separate a b
  · exact Or.inl (m.R.trans (h.bound a) (after b))
  · exact Or.inr (Or.inl (m.R.trans (h.bound b) (after a)))
  · exact g.separate a b

theorem withScript (hx : Γ.sat σ x) (hz : Num m.O Γ (fun _ => z))
    (hn : Num m.O Γ (fun _ => n)) (reader : Reader m Γ T) (h : Layout m n T)
    (small : m.O.le n (m.O.len z)) (nz : m.O.len z ≠ m.O.zero) {Q : Prop}
    (k : ∀ {Δ : Ctx m.D} {r : Δ.X → Γ.X}, Ext Δ Γ r →
      ∀ {τ : Val m.D} {y : Δ.X}, Δ.sat τ y → r y = x →
      ∀ q C, WNum m.h Δ (fun _ => q) → RuleDef m.O Δ (fun _ => C) →
        Compacted m n (Keep m z T) (Token m z T) C q →
        (∀ {i j v}, T i j v → Slot m n (Keep m z T) (Token m z T) i j v) → Q) : Q := by
  refine withCompacted (m := m) (P := fun _ => Keep m z T) (F := fun _ => Token m z T)
    hx hz hn (Keep.defn hz reader) (Token.defn hz reader) small nz (h.digits z) ?_
  intro Δ r e τ y hy eq q C hq hC c
  exact k e hy eq q C hq hC c (h.slot small)

end SIT.Sharp.Padded

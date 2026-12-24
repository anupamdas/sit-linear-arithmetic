import SIT.SharpNameForm

/-!
# Binding entire printed names in a sharp definability proof

Quantify only the unary index and the token length. With these parameters
fixed, the ordinary output word is available through its sharp bit reader.
-/
namespace SIT.Sharp.Names
open FragName.Templates FragModal Semantics Words FragDef
noncomputable section
variable {m : World} {z b r i j p : m.D} {u v w : m.R.Word} {W : List Nat}
  {Γ : Ctx m.D} {Z B R I : Fn Γ} {U : WFn m.h Γ} {G : Γ.X → m.R.Word → Prop}

namespace Layout
variable {L : Layout}

def cap (L : Layout) (m : World) (i : m.D) :=
  power m.R (m.R.addFn (m.O.succ (m.O.add i i)) (m.R.emb 2)) (2*(4*L.rate+1))

theorem cap.num (L : Layout) (hi : Num m.O Γ I) :
    Num m.O Γ (fun y => L.cap m (I y)) :=
  Num.power m.h (Num.radd m.h (hi.add hi).succ (Num.emb m.h Γ 2)) _

theorem Prints.cap (g : Budget.Block m.h (m.O.len z) b r) (le : m.O.le (m.O.len i) b)
    (h : L.Prints m z b r i u) : m.O.le u.code (L.cap m i) := by
  apply polynomial m.h (m.O.succ (m.O.add i i)) (4*L.rate+1)
  have bd := m.R.mul_le_mul_right (m.R.emb 4) (h.1.bound g le)
  rw [m.R.mul_comm (m.R.mulFn _ _) (m.R.emb 4),← m.R.mul_assoc,m.R.mul_emb] at bd
  rw [m.h.len_odd,← m.h.mul_eq,← m.R.add_emb,m.R.add_mul,m.R.one_mul]
  change m.M.le (m.h.lenOps.len u.code) _
  rw [(size_jump u).code_len u]
  exact m.R.add_le_add bd (by
    rw [m.h.emb_one]; exact m.h.discrete.one_le (m.h.discrete.succ_ne_zero _))

theorem bind (L : Layout) (hz : Num m.O Γ Z) (hb : Num m.O Γ B) (hr : Num m.O Γ R)
    (hi : Num m.O Γ I) (g : ∀ y, Budget.Block m.h (m.O.len (Z y)) (B y) (R y))
    (le : ∀ y, m.O.le (m.O.len (I y)) (B y))
    (h : ∀ {Δ : Ctx m.D} {s : Δ.X → Γ.X}, Ext Δ Γ s → ∀ {v : WFn m.h Δ},
      WordDef m Δ v → Pred m.O Δ (fun y => G (s y) (v y))) :
    Pred m.O Γ (fun y => ∃ v, L.Prints m (Z y) (B y) (R y) (I y) v ∧ G y v) := by
  let out := fun y => Classical.choose (Prints.total (g y) L (le y))
  have ho (y) : L.Prints m (Z y) (B y) (R y) (I y) (out y) :=
    Classical.choose_spec (Prints.total (g y) L (le y))
  have hc := cap.num (m:=m) L hi
  have bound (y) := (ho y).cap (g y) (le y)
  refine (hc.sharpEx (F:=fun y n => m.h.size (out y) = n ∧ G y (out y)) ?_).congr ?_
  · intro Δ t e n hn
    have hs : Pred m.O Δ (fun y => m.h.size (out (t y)) = n y) :=
      (ShortSize.defn L m (hz.lift e) (hb.lift e) (hr.lift e) (hi.lift e) hn).congr
        (fun y => (ho (t y)).size (g _) (le _))
    apply hs.guard (Q:=fun y => G (t y) (out (t y)))
    let pred := fun y => m.h.size (out (t y)) = n y
    have f := Δ.subExt pred
    have ef := e.comp f
    have sz : Num m.O (Δ.sub pred) (fun y => m.h.size (out (t y.val))) :=
      (hn.lift f).congr (fun y => y.property.symm)
    apply h ef (v:=fun y => out (t y.val))
    refine ⟨sz,⟨_,hc.lift ef,fun _ => bound _⟩,?_⟩
    intro Θ q d j hj
    have e' := ef.comp d
    have w := Num.rmul m.h (sz.lift d) (Num.emb m.h Θ 4)
    refine ((w.leS hj).neg.and (Read.defn L m (hz.lift e') (hb.lift e') (hr.lift e')
      (hi.lift e') hj)).congr ?_
    intro y
    have p := ho (t (q y).val)
    exact ⟨fun s => (p.2 _ s.1).mpr s.2,fun s => ⟨WordDef.raw_lt s,(p.2 _ (WordDef.raw_lt s)).mp s⟩⟩
  · intro y
    constructor
    · rintro ⟨_,_,_,hy⟩
      exact ⟨_,ho y,hy⟩
    · rintro ⟨v,hv,hy⟩
      have eq := hv.unique (g y) (le y) (ho y)
      exact ⟨_,m.R.trans (size_bound _) (m.h.len_mono (bound y)),rfl,eq ▸ hy⟩

end Layout

def Graph (W : List Nat) (m : World) (z b r : m.D) (u v : m.R.Word) :=
  ∃ i, Index m u i ∧ m.O.le (m.O.len i) b ∧ (layout W).Prints m z b r i v

theorem Graph.bind (W : List Nat) (hz : Num m.O Γ Z) (hb : Num m.O Γ B)
    (hr : Num m.O Γ R) (hw : WordDef m Γ U)
    (g : ∀ y, Budget.Block m.h (m.O.len (Z y)) (B y) (R y))
    (h : ∀ {Δ : Ctx m.D} {s : Δ.X → Γ.X}, Ext Δ Γ s → ∀ {v : WFn m.h Δ},
      WordDef m Δ v → Pred m.O Δ (fun y => G (s y) (v y))) :
    Pred m.O Γ (fun y => ∃ v, Graph W m (Z y) (B y) (R y) (U y) v ∧ G y v) := by
  obtain ⟨c,hc,cap⟩ := hw.cap
  refine (hc.sharpEx (F:=fun y i => Index m (U y) i ∧ m.O.le (m.O.len i) (B y) ∧
    ∃ v, (layout W).Prints m (Z y) (B y) (R y) i v ∧ G y v) ?_).congr ?_
  · intro Δ t e i hi
    apply ((hw.lift e).isName.and ((hw.size.lift e).eqS hi.succ) |>.congr
      (Q:=fun y => Index m (U (t y)) (i y)) (fun _ => Index.iff.symm)).and
    apply (hi.len.leS (hb.lift e)).guard
    have f := Δ.subExt (fun y => m.O.le (m.O.len (i y)) (B (t y)))
    have ef := e.comp f
    exact Layout.bind (Γ:=Δ.sub (fun y => m.O.le (m.O.len (i y)) (B (t y)))) (G:=fun y => G (t y.val)) (layout W) (hz.lift ef)
      (hb.lift ef) (hr.lift ef) (hi.lift f) (fun _ => g _) (fun y => y.property)
      (fun {_ _} e' => h (ef.comp e'))
  · intro y
    constructor
    · rintro ⟨i,_,hi,l,v,hv,hy⟩
      exact ⟨v,⟨i,hi,l,hv⟩,hy⟩
    · rintro ⟨v,⟨i,hi,l,hv⟩,hy⟩
      exact ⟨i,m.R.trans hi.bound (m.h.len_mono (cap _)),hi,l,v,hv,hy⟩

variable (g : Budget.Block m.h (m.O.len z) b r)
include g

theorem Graph.total (W : List Nat) (hn : u.isName)
    (hl : m.O.le (m.h.size u) (m.O.len p)) (hp : m.O.le (m.O.len (m.O.len p)) b) :
    ∃ v, Graph W m z b r u v := by
  obtain ⟨i,hi⟩ := Index.exists_index (m:=m) hn
  rw [hi.size] at hl
  have l := m.R.trans (m.h.len_mono (m.R.trans (le_add m.h i m.O.one) hl)) hp
  obtain ⟨v,hv⟩ := Layout.Prints.total g (layout W) l
  exact ⟨v,i,hi,l,hv⟩

theorem Graph.unique (h : Graph W m z b r u v) (f : Graph W m z b r u w) : v=w := by
  obtain ⟨_,hi,l,hv⟩ := h
  obtain ⟨_,hj,_,hw⟩ := f
  obtain rfl := hi.unique hj
  exact hv.unique g l hw

theorem Graph.bound (h : Graph W m z b r u v) :
    m.O.le (m.h.size v) (m.R.mulFn (m.R.emb (layout W).rate) (m.h.size u)) := by
  obtain ⟨_,hi,l,hv⟩ := h
  exact Names.bound g l hi hv

theorem Graph.valid (h : Graph W m z b r u v) : Valid v := by
  obtain ⟨_,_,l,hv⟩ := h
  obtain ⟨x,hx⟩ := Raw.total g W l
  rw [hv.unique g l hx]
  exact (hx.valid g l).wrap W

theorem Graph.standard (n : Nat) (h : Graph W m z b r (m.R.word (varWord n)) v) :
    v = m.R.word (word (desc W (SIT.Names.encode n))) := by
  obtain ⟨i,hi,l,hv⟩ := h
  have e := hi.unique (Index.standard m n)
  subst i
  exact literal_eq g W n l hv

end
end SIT.Sharp.Names

import SIT.SharpNameGraph
import Bridge.NameForm

/-!
# Binding entire printed names in a sharp definability proof

Quantify only the unary index and the token length. With these parameters
fixed, the ordinary output word is available through its sharp bit reader.
-/
namespace SIT.Sharp.Recast.Names
variable [View]
open Sharp.Names (Layout)
open QNames FragModal Semantics Words FragDef
noncomputable section
variable {m : World} {z b r i j p : m.D} {u v w : m.R.Word} {W : List Nat}
  {Γ : Ctx m.D} {Z B R I : Fn Γ} {U : WFn m.h Γ} {G : Γ.X → m.R.Word → Prop}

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
      (Q:=fun y => Index m (U (t y)) (i y)) (fun _ => Sharp.Names.Index.iff.symm)).and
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
  obtain ⟨i,hi⟩ := Sharp.Names.Index.exists_index (m:=m) hn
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
  have e := hi.unique (Sharp.Names.Index.standard m n)
  subst i
  exact literal_eq g W n l hv

end
end SIT.Sharp.Recast.Names

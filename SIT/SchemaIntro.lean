import SIT.ModelSchema

/-!
# Axiom introduction in every model

No anchors or standardness conditions on the parameters are required.
All the bounds needed by the axiom recogniser follow from containment in
the actual printed instance.
-/
namespace SIT.ModelSchema
open Param Semantics Words

namespace Printed

open RingOps.Word (cat)
variable (m : Model)

def eqW (a b : m.R.Word) :=
  cat m.ind (m.R.word [.eq]) (cat m.ind a b)
def zeroW (a : m.R.Word) :=
  cat m.ind (m.R.word [.zero]) a
def succW (a b : m.R.Word) :=
  cat m.ind (m.R.word [.succ]) (cat m.ind a b)
def addW (a b c : m.R.Word) :=
  cat m.ind (m.R.word [.add]) (cat m.ind (cat m.ind a b) c)
def mulW (a b c : m.R.Word) :=
  cat m.ind (m.R.word [.mul]) (cat m.ind (cat m.ind a b) c)
def leW (a b : m.R.Word) :=
  cat m.ind (m.R.word [.le]) (cat m.ind a b)
def impW (a b : m.R.Word) :=
  cat m.ind (m.R.word [.imp]) (cat m.ind a b)
def negW (a : m.R.Word) :=
  cat m.ind (m.R.word [.neg]) a
def iffW (a b : m.R.Word) :=
  cat m.ind (m.R.word [.iff]) (cat m.ind a b)
def allW (a b : m.R.Word) :=
  cat m.ind (m.R.word [.all]) (cat m.ind a b)
def bdW (a b c : m.R.Word) :=
  cat m.ind (m.R.word [.bd]) (cat m.ind (cat m.ind a b) c)

def exW (x a : m.R.Word) := negW m (allW m x (negW m a))
def conjW (a b : m.R.Word) := negW m (impW m a (negW m b))
def indW (a : m.R.Word) :=
  let x := m.R.word (varWord 0)
  let y := m.R.word (varWord 1)
  impW m (conjW m (allW m x (impW m (zeroW m x) a))
    (allW m y (impW m (allW m x (impW m (eqW m x y) a))
      (allW m x (impW m (succW m y x) a))))) (allW m x a)

end Printed

open Printed
variable {m : Model}

private theorem left {a b c : m.R.Word} (h : m.M.le a.code b.code) :
    m.M.le a.code (RingOps.Word.cat m.ind b c).code :=
  m.R.trans h (RingOps.Word.left_le_cat_code m.ind _ _)

private theorem right {a b c : m.R.Word} (h : m.M.le a.code c.code) :
    m.M.le a.code (RingOps.Word.cat m.ind b c).code :=
  m.R.trans h (RingOps.Word.right_le_cat_code m.ind _ _)

namespace Syntax

variable (g : Syntax m)

theorem ax_k {A B : m.R.Word}
    (hA : g.form A) (hB : g.form B) :
    g.ax (impW m A (impW m B A)) := by
  refine Or.inl (Or.inl (?_))
  exact ⟨A, right (left (m.R.refl _)), hA,
    B, right (right (right (left (m.R.refl _)))), hB, rfl⟩

theorem ax_s {A B C : m.R.Word}
    (hA : g.form A) (hB : g.form B) (hC : g.form C) :
    g.ax (impW m (impW m A (impW m B C)) (impW m (impW m A B) (impW m A C))) := by
  refine Or.inl (Or.inr (Or.inl (?_)))
  exact ⟨A, right (left (right (left (m.R.refl _)))), hA,
    B, right (left (right (right (right (left (m.R.refl _)))))), hB,
    C, right (left (right (right (right (right (m.R.refl _)))))), hC, rfl⟩

theorem ax_cl {A B : m.R.Word}
    (hA : g.form A) (hB : g.form B) :
    g.ax (impW m (impW m (negW m A) (negW m B)) (impW m B A)) := by
  refine Or.inl (Or.inr (Or.inr (Or.inl (?_))))
  exact ⟨A, right (right (right (right (m.R.refl _)))), hA,
    B, right (right (right (left (m.R.refl _)))), hB, rfl⟩

theorem ax_iL {A B : m.R.Word}
    (hA : g.form A) (hB : g.form B) :
    g.ax (impW m (iffW m A B) (impW m A B)) := by
  refine Or.inl (Or.inr (Or.inr (Or.inr (Or.inl (?_)))))
  exact ⟨A, right (left (right (left (m.R.refl _)))), hA,
    B, right (left (right (right (m.R.refl _)))), hB, rfl⟩

theorem ax_iR {A B : m.R.Word}
    (hA : g.form A) (hB : g.form B) :
    g.ax (impW m (iffW m A B) (impW m B A)) := by
  refine Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (?_))))))
  exact ⟨A, right (left (right (left (m.R.refl _)))), hA,
    B, right (left (right (right (m.R.refl _)))), hB, rfl⟩

theorem ax_iI {A B : m.R.Word}
    (hA : g.form A) (hB : g.form B) :
    g.ax (impW m (impW m A B) (impW m (impW m B A) (iffW m A B))) := by
  refine Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (?_))))))
  exact ⟨A, right (left (right (left (m.R.refl _)))), hA,
    B, right (left (right (right (m.R.refl _)))), hB, rfl⟩

theorem ax_dist {x A B : m.R.Word}
    (hx : g.name x) (hA : g.form A) (hB : g.form B) :
    g.ax (impW m (allW m x (impW m A B)) (impW m (allW m x A) (allW m x B))) := by
  refine Or.inr (Or.inl (Or.inl (?_)))
  exact ⟨x, right (left (right (left (m.R.refl _)))), hx,
    A, right (left (right (right (right (left (m.R.refl _)))))), hA,
    B, right (left (right (right (right (right (m.R.refl _)))))), hB, rfl⟩

theorem ax_t {x A : m.R.Word}
    (hx : g.name x) (hA : g.form A) :
    g.ax (impW m (allW m x A) A) := by
  refine Or.inr (Or.inl (Or.inr (Or.inl (?_))))
  exact ⟨x, right (left (right (left (m.R.refl _)))), hx,
    A, right (right (m.R.refl _)), hA, rfl⟩

theorem ax_four {x A : m.R.Word}
    (hx : g.name x) (hA : g.form A) :
    g.ax (impW m (allW m x A) (allW m x (allW m x A))) := by
  refine Or.inr (Or.inl (Or.inr (Or.inr (Or.inl (?_)))))
  exact ⟨x, right (left (right (left (m.R.refl _)))), hx,
    A, right (left (right (right (m.R.refl _)))), hA, rfl⟩

theorem ax_comm {x y A : m.R.Word}
    (hx : g.name x) (hy : g.name y) (hA : g.form A) :
    g.ax (impW m (allW m x (allW m y A)) (allW m y (allW m x A))) := by
  refine Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inl (?_))))))
  exact ⟨x, right (left (right (left (m.R.refl _)))), hx,
    y, right (right (right (left (m.R.refl _)))), hy,
    A, right (left (right (right (right (right (m.R.refl _)))))), hA, rfl⟩

theorem ax_five {x A : m.R.Word}
    (hx : g.name x) (hA : g.form A) :
    g.ax (impW m (negW m (allW m x A)) (allW m x (negW m (allW m x A)))) := by
  refine Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (?_))))))
  exact ⟨x, right (right (right (left (m.R.refl _)))), hx,
    A, right (left (right (right (right (m.R.refl _))))), hA, rfl⟩

theorem ax_eqRefl {x : m.R.Word}
    (hx : g.name x) :
    g.ax (eqW m x x) := by
  refine Or.inr (Or.inr (Or.inl (Or.inl (?_))))
  exact ⟨x, right (left (m.R.refl _)), hx, rfl⟩

theorem ax_eqSymm {x y : m.R.Word}
    (hx : g.name x) (hy : g.name y) :
    g.ax (impW m (eqW m x y) (eqW m y x)) := by
  refine Or.inr (Or.inr (Or.inl (Or.inr (Or.inl (?_)))))
  exact ⟨x, right (left (right (left (m.R.refl _)))), hx,
    y, right (left (right (right (m.R.refl _)))), hy, rfl⟩

theorem ax_eqTrans {x y z : m.R.Word}
    (hx : g.name x) (hy : g.name y) (hz : g.name z) :
    g.ax (impW m (eqW m x y) (impW m (eqW m y z) (eqW m x z))) := by
  refine Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inl (?_))))))
  exact ⟨x, right (left (right (left (m.R.refl _)))), hx,
    y, right (left (right (right (m.R.refl _)))), hy,
    z, right (right (right (left (right (right (m.R.refl _)))))), hz, rfl⟩

theorem ax_den {x y : m.R.Word}
    (hx : g.name x) (hy : g.name y)
    (hxy : x ≠ y) :
    g.ax (exW m x (eqW m x y)) := by
  refine Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inl (?_)))))))
  exact ⟨x, right (right (left (m.R.refl _))), hx,
    y, right (right (right (right (right (right (m.R.refl _)))))), hy,
    hxy, rfl⟩

theorem ax_ax12 {x y A : m.R.Word}
    (hx : g.name x) (hy : g.name y) (hA : g.form A) :
    g.ax (impW m (eqW m x y) (impW m (allW m y A) (allW m x (impW m (eqW m x y) A)))) := by
  refine Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (?_))))))))
  exact ⟨x, right (left (right (left (m.R.refl _)))), hx,
    y, right (left (right (right (m.R.refl _)))), hy,
    A, right (right (right (left (right (right (m.R.refl _)))))), hA, rfl⟩

theorem ax_bd {x y A : m.R.Word}
    (hx : g.name x) (hy : g.name y) (hA : g.form A)
    (hxy : x ≠ y) :
    g.ax (iffW m (bdW m x y A) (allW m x (impW m (leW m x y) A))) := by
  refine Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (?_)))))))))
  exact ⟨x, right (right (right (left (m.R.refl _)))), hx,
    y, right (left (right (left (right (m.R.refl _))))), hy,
    A, right (left (right (right (m.R.refl _)))), hA,
    hxy, rfl⟩

theorem ax_ind {A : m.R.Word}
    (hA : g.matrix A) :
    g.ax (indW m A) := by
  refine Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (?_)))))))))
  exact ⟨A, right (right (right (right (m.R.refl _)))), hA, rfl⟩

theorem ax_congr_zero {x y : m.R.Word}
    (hx : g.name x) (hy : g.name y) :
    g.ax (impW m (eqW m x y) (impW m (zeroW m x) (zeroW m y))) := by
  refine Or.inr (Or.inr (Or.inr (Or.inl (Or.inl (?_)))))
  exact ⟨x, right (left (right (left (m.R.refl _)))), hx,
    y, right (left (right (right (m.R.refl _)))), hy, rfl⟩

theorem ax_congr_succL {z x y : m.R.Word}
    (hz : g.name z) (hx : g.name x) (hy : g.name y) :
    g.ax (impW m (eqW m x y) (impW m (succW m x z) (succW m y z))) := by
  refine Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inl (?_))))))
  exact ⟨z, right (right (right (left (right (right (m.R.refl _)))))), hz,
    x, right (left (right (left (m.R.refl _)))), hx,
    y, right (left (right (right (m.R.refl _)))), hy, rfl⟩

theorem ax_congr_succR {z x y : m.R.Word}
    (hz : g.name z) (hx : g.name x) (hy : g.name y) :
    g.ax (impW m (eqW m x y) (impW m (succW m z x) (succW m z y))) := by
  refine Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inl (?_)))))))
  exact ⟨z, right (right (right (left (right (left (m.R.refl _)))))), hz,
    x, right (left (right (left (m.R.refl _)))), hx,
    y, right (left (right (right (m.R.refl _)))), hy, rfl⟩

theorem ax_congr_leL {z x y : m.R.Word}
    (hz : g.name z) (hx : g.name x) (hy : g.name y) :
    g.ax (impW m (eqW m x y) (impW m (leW m x z) (leW m y z))) := by
  refine Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inl (?_))))))))
  exact ⟨z, right (right (right (left (right (right (m.R.refl _)))))), hz,
    x, right (left (right (left (m.R.refl _)))), hx,
    y, right (left (right (right (m.R.refl _)))), hy, rfl⟩

theorem ax_congr_leR {z x y : m.R.Word}
    (hz : g.name z) (hx : g.name x) (hy : g.name y) :
    g.ax (impW m (eqW m x y) (impW m (leW m z x) (leW m z y))) := by
  refine Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (?_)))))))))
  exact ⟨z, right (right (right (left (right (left (m.R.refl _)))))), hz,
    x, right (left (right (left (m.R.refl _)))), hx,
    y, right (left (right (right (m.R.refl _)))), hy, rfl⟩

theorem ax_congr_addL {z t x y : m.R.Word}
    (hz : g.name z) (ht : g.name t) (hx : g.name x) (hy : g.name y) :
    g.ax (impW m (eqW m x y) (impW m (addW m x z t) (addW m y z t))) := by
  refine Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (?_))))))))))
  exact ⟨z, right (right (right (left (right (left (right (m.R.refl _))))))), hz,
    t, right (right (right (left (right (right (m.R.refl _)))))), ht,
    x, right (left (right (left (m.R.refl _)))), hx,
    y, right (left (right (right (m.R.refl _)))), hy, rfl⟩

theorem ax_congr_addM {z t x y : m.R.Word}
    (hz : g.name z) (ht : g.name t) (hx : g.name x) (hy : g.name y) :
    g.ax (impW m (eqW m x y) (impW m (addW m z x t) (addW m z y t))) := by
  refine Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (?_)))))))))))
  exact ⟨z, right (right (right (left (right (left (left (m.R.refl _))))))), hz,
    t, right (right (right (left (right (right (m.R.refl _)))))), ht,
    x, right (left (right (left (m.R.refl _)))), hx,
    y, right (left (right (right (m.R.refl _)))), hy, rfl⟩

theorem ax_congr_addR {z t x y : m.R.Word}
    (hz : g.name z) (ht : g.name t) (hx : g.name x) (hy : g.name y) :
    g.ax (impW m (eqW m x y) (impW m (addW m z t x) (addW m z t y))) := by
  refine Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (?_))))))))))))
  exact ⟨z, right (right (right (left (right (left (left (m.R.refl _))))))), hz,
    t, right (right (right (left (right (left (right (m.R.refl _))))))), ht,
    x, right (left (right (left (m.R.refl _)))), hx,
    y, right (left (right (right (m.R.refl _)))), hy, rfl⟩

theorem ax_congr_mulL {z t x y : m.R.Word}
    (hz : g.name z) (ht : g.name t) (hx : g.name x) (hy : g.name y) :
    g.ax (impW m (eqW m x y) (impW m (mulW m x z t) (mulW m y z t))) := by
  refine Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (?_)))))))))))))
  exact ⟨z, right (right (right (left (right (left (right (m.R.refl _))))))), hz,
    t, right (right (right (left (right (right (m.R.refl _)))))), ht,
    x, right (left (right (left (m.R.refl _)))), hx,
    y, right (left (right (right (m.R.refl _)))), hy, rfl⟩

theorem ax_congr_mulM {z t x y : m.R.Word}
    (hz : g.name z) (ht : g.name t) (hx : g.name x) (hy : g.name y) :
    g.ax (impW m (eqW m x y) (impW m (mulW m z x t) (mulW m z y t))) := by
  refine Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (?_))))))))))))))
  exact ⟨z, right (right (right (left (right (left (left (m.R.refl _))))))), hz,
    t, right (right (right (left (right (right (m.R.refl _)))))), ht,
    x, right (left (right (left (m.R.refl _)))), hx,
    y, right (left (right (right (m.R.refl _)))), hy, rfl⟩

theorem ax_congr_mulR {z t x y : m.R.Word}
    (hz : g.name z) (ht : g.name t) (hx : g.name x) (hy : g.name y) :
    g.ax (impW m (eqW m x y) (impW m (mulW m z t x) (mulW m z t y))) := by
  refine Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (?_))))))))))))))
  exact ⟨z, right (right (right (left (right (left (left (m.R.refl _))))))), hz,
    t, right (right (right (left (right (left (right (m.R.refl _))))))), ht,
    x, right (left (right (left (m.R.refl _)))), hx,
    y, right (left (right (right (m.R.refl _)))), hy, rfl⟩

theorem ax_vac_eq {y z x : m.R.Word}
    (hy : g.name y) (hz : g.name z) (hx : g.name x)
    (hxy : x ≠ y) (hxz : x ≠ z) :
    g.ax (impW m (eqW m y z) (allW m x (eqW m y z))) := by
  refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inl (?_))))))
  exact ⟨y, right (left (right (left (m.R.refl _)))), hy,
    z, right (left (right (right (m.R.refl _)))), hz,
    x, right (right (right (left (m.R.refl _)))), hx,
    ⟨hxy, hxz⟩, rfl⟩

theorem ax_vac_zero {y x : m.R.Word}
    (hy : g.name y) (hx : g.name x)
    (hxy : x ≠ y) :
    g.ax (impW m (zeroW m y) (allW m x (zeroW m y))) := by
  refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inl (?_)))))))
  exact ⟨y, right (left (right (m.R.refl _))), hy,
    x, right (right (right (left (m.R.refl _)))), hx,
    hxy, rfl⟩

theorem ax_vac_succ {y z x : m.R.Word}
    (hy : g.name y) (hz : g.name z) (hx : g.name x)
    (hxy : x ≠ y) (hxz : x ≠ z) :
    g.ax (impW m (succW m y z) (allW m x (succW m y z))) := by
  refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inl (?_))))))))
  exact ⟨y, right (left (right (left (m.R.refl _)))), hy,
    z, right (left (right (right (m.R.refl _)))), hz,
    x, right (right (right (left (m.R.refl _)))), hx,
    ⟨hxy, hxz⟩, rfl⟩

theorem ax_vac_add {y z t x : m.R.Word}
    (hy : g.name y) (hz : g.name z) (ht : g.name t) (hx : g.name x)
    (hxy : x ≠ y) (hxz : x ≠ z) (hxt : x ≠ t) :
    g.ax (impW m (addW m y z t) (allW m x (addW m y z t))) := by
  refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inl (?_)))))))))
  exact ⟨y, right (left (right (left (left (m.R.refl _))))), hy,
    z, right (left (right (left (right (m.R.refl _))))), hz,
    t, right (left (right (right (m.R.refl _)))), ht,
    x, right (right (right (left (m.R.refl _)))), hx,
    ⟨hxy, hxz, hxt⟩, rfl⟩

theorem ax_vac_mul {y z t x : m.R.Word}
    (hy : g.name y) (hz : g.name z) (ht : g.name t) (hx : g.name x)
    (hxy : x ≠ y) (hxz : x ≠ z) (hxt : x ≠ t) :
    g.ax (impW m (mulW m y z t) (allW m x (mulW m y z t))) := by
  refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (?_))))))))))
  exact ⟨y, right (left (right (left (left (m.R.refl _))))), hy,
    z, right (left (right (left (right (m.R.refl _))))), hz,
    t, right (left (right (right (m.R.refl _)))), ht,
    x, right (right (right (left (m.R.refl _)))), hx,
    ⟨hxy, hxz, hxt⟩, rfl⟩

theorem ax_vac_le {y z x : m.R.Word}
    (hy : g.name y) (hz : g.name z) (hx : g.name x)
    (hxy : x ≠ y) (hxz : x ≠ z) :
    g.ax (impW m (leW m y z) (allW m x (leW m y z))) := by
  refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (?_))))))))))
  exact ⟨y, right (left (right (left (m.R.refl _)))), hy,
    z, right (left (right (right (m.R.refl _)))), hz,
    x, right (right (right (left (m.R.refl _)))), hx,
    ⟨hxy, hxz⟩, rfl⟩

theorem ax_basic {A : Fm} (h : A ∈ Arithmetic.base) :
    g.ax (m.R.word (word A)) :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨A,h,rfl⟩))))

end Syntax
end SIT.ModelSchema

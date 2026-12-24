import SIT.FragCheckModel

/-!
# Axiom introduction in every model

No anchors or standardness conditions on the parameters are required.
All the bounds needed by the axiom recogniser follow from containment in
the actual printed instance.
-/
namespace SIT.FragCheck.Pattern
open FragModal Semantics Words
variable {T : Theory}

namespace Printed

open FragWord.Word (cat)
variable (hp : T.HasWords) (m : Model T)

def eqW (a b : m.R.Word) :=
  cat (m.laws hp) (m.R.word [.eq]) (cat (m.laws hp) a b)
def zeroW (a : m.R.Word) :=
  cat (m.laws hp) (m.R.word [.zero]) a
def succW (a b : m.R.Word) :=
  cat (m.laws hp) (m.R.word [.succ]) (cat (m.laws hp) a b)
def addW (a b c : m.R.Word) :=
  cat (m.laws hp) (m.R.word [.add]) (cat (m.laws hp) (cat (m.laws hp) a b) c)
def mulW (a b c : m.R.Word) :=
  cat (m.laws hp) (m.R.word [.mul]) (cat (m.laws hp) (cat (m.laws hp) a b) c)
def leW (a b : m.R.Word) :=
  cat (m.laws hp) (m.R.word [.le]) (cat (m.laws hp) a b)
def impW (a b : m.R.Word) :=
  cat (m.laws hp) (m.R.word [.imp]) (cat (m.laws hp) a b)
def negW (a : m.R.Word) :=
  cat (m.laws hp) (m.R.word [.neg]) a
def iffW (a b : m.R.Word) :=
  cat (m.laws hp) (m.R.word [.iff]) (cat (m.laws hp) a b)
def allW (a b : m.R.Word) :=
  cat (m.laws hp) (m.R.word [.all]) (cat (m.laws hp) a b)
def bdW (a b c : m.R.Word) :=
  cat (m.laws hp) (m.R.word [.bd]) (cat (m.laws hp) (cat (m.laws hp) a b) c)

def exW (x a : m.R.Word) := negW hp m (allW hp m x (negW hp m a))
def conjW (a b : m.R.Word) := negW hp m (impW hp m a (negW hp m b))
def indW (a : m.R.Word) :=
  let x := m.R.word (varWord 0)
  let y := m.R.word (varWord 1)
  impW hp m (conjW hp m (allW hp m x (impW hp m (zeroW hp m x) a))
    (allW hp m y (impW hp m (allW hp m x (impW hp m (eqW hp m x y) a))
      (allW hp m x (impW hp m (succW hp m y x) a))))) (allW hp m x a)

end Printed

open Printed
variable {m : Model T}
variable (hp : T.HasWords)

private theorem left {a b c : m.R.Word} (h : m.M.le a.code b.code) :
    m.M.le a.code (FragWord.Word.cat (m.laws hp) b c).code :=
  m.R.trans h (FragWord.Word.left_le_cat_code (m.laws hp) _ _)

private theorem right {a b c : m.R.Word} (h : m.M.le a.code c.code) :
    m.M.le a.code (FragWord.Word.cat (m.laws hp) b c).code :=
  m.R.trans h (FragWord.Word.right_le_cat_code (m.laws hp) _ _)

namespace Syntax

variable (g : Syntax m)

theorem ax_k {A B : m.R.Word}
    (hA : g.form A) (hB : g.form B) :
    g.ax hp (impW hp m A (impW hp m B A)) := by
  refine Or.inl (Or.inl (?_))
  exact ⟨A, right hp (left hp (m.R.refl _)), hA,
    B, right hp (right hp (right hp (left hp (m.R.refl _)))), hB, rfl⟩

theorem ax_s {A B C : m.R.Word}
    (hA : g.form A) (hB : g.form B) (hC : g.form C) :
    g.ax hp (impW hp m (impW hp m A (impW hp m B C)) (impW hp m (impW hp m A B) (impW hp m A C))) := by
  refine Or.inl (Or.inr (Or.inl (?_)))
  exact ⟨A, right hp (left hp (right hp (left hp (m.R.refl _)))), hA,
    B, right hp (left hp (right hp (right hp (right hp (left hp (m.R.refl _)))))), hB,
    C, right hp (left hp (right hp (right hp (right hp (right hp (m.R.refl _)))))), hC, rfl⟩

theorem ax_cl {A B : m.R.Word}
    (hA : g.form A) (hB : g.form B) :
    g.ax hp (impW hp m (impW hp m (negW hp m A) (negW hp m B)) (impW hp m B A)) := by
  refine Or.inl (Or.inr (Or.inr (Or.inl (?_))))
  exact ⟨A, right hp (right hp (right hp (right hp (m.R.refl _)))), hA,
    B, right hp (right hp (right hp (left hp (m.R.refl _)))), hB, rfl⟩

theorem ax_iL {A B : m.R.Word}
    (hA : g.form A) (hB : g.form B) :
    g.ax hp (impW hp m (iffW hp m A B) (impW hp m A B)) := by
  refine Or.inl (Or.inr (Or.inr (Or.inr (Or.inl (?_)))))
  exact ⟨A, right hp (left hp (right hp (left hp (m.R.refl _)))), hA,
    B, right hp (left hp (right hp (right hp (m.R.refl _)))), hB, rfl⟩

theorem ax_iR {A B : m.R.Word}
    (hA : g.form A) (hB : g.form B) :
    g.ax hp (impW hp m (iffW hp m A B) (impW hp m B A)) := by
  refine Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (?_))))))
  exact ⟨A, right hp (left hp (right hp (left hp (m.R.refl _)))), hA,
    B, right hp (left hp (right hp (right hp (m.R.refl _)))), hB, rfl⟩

theorem ax_iI {A B : m.R.Word}
    (hA : g.form A) (hB : g.form B) :
    g.ax hp (impW hp m (impW hp m A B) (impW hp m (impW hp m B A) (iffW hp m A B))) := by
  refine Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (?_))))))
  exact ⟨A, right hp (left hp (right hp (left hp (m.R.refl _)))), hA,
    B, right hp (left hp (right hp (right hp (m.R.refl _)))), hB, rfl⟩

theorem ax_dist {x A B : m.R.Word}
    (hx : g.name x) (hA : g.form A) (hB : g.form B) :
    g.ax hp (impW hp m (allW hp m x (impW hp m A B)) (impW hp m (allW hp m x A) (allW hp m x B))) := by
  refine Or.inr (Or.inl (Or.inl (?_)))
  exact ⟨x, right hp (left hp (right hp (left hp (m.R.refl _)))), hx,
    A, right hp (left hp (right hp (right hp (right hp (left hp (m.R.refl _)))))), hA,
    B, right hp (left hp (right hp (right hp (right hp (right hp (m.R.refl _)))))), hB, rfl⟩

theorem ax_t {x A : m.R.Word}
    (hx : g.name x) (hA : g.form A) :
    g.ax hp (impW hp m (allW hp m x A) A) := by
  refine Or.inr (Or.inl (Or.inr (Or.inl (?_))))
  exact ⟨x, right hp (left hp (right hp (left hp (m.R.refl _)))), hx,
    A, right hp (right hp (m.R.refl _)), hA, rfl⟩

theorem ax_four {x A : m.R.Word}
    (hx : g.name x) (hA : g.form A) :
    g.ax hp (impW hp m (allW hp m x A) (allW hp m x (allW hp m x A))) := by
  refine Or.inr (Or.inl (Or.inr (Or.inr (Or.inl (?_)))))
  exact ⟨x, right hp (left hp (right hp (left hp (m.R.refl _)))), hx,
    A, right hp (left hp (right hp (right hp (m.R.refl _)))), hA, rfl⟩

theorem ax_comm {x y A : m.R.Word}
    (hx : g.name x) (hy : g.name y) (hA : g.form A) :
    g.ax hp (impW hp m (allW hp m x (allW hp m y A)) (allW hp m y (allW hp m x A))) := by
  refine Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inl (?_))))))
  exact ⟨x, right hp (left hp (right hp (left hp (m.R.refl _)))), hx,
    y, right hp (right hp (right hp (left hp (m.R.refl _)))), hy,
    A, right hp (left hp (right hp (right hp (right hp (right hp (m.R.refl _)))))), hA, rfl⟩

theorem ax_five {x A : m.R.Word}
    (hx : g.name x) (hA : g.form A) :
    g.ax hp (impW hp m (negW hp m (allW hp m x A)) (allW hp m x (negW hp m (allW hp m x A)))) := by
  refine Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (?_))))))
  exact ⟨x, right hp (right hp (right hp (left hp (m.R.refl _)))), hx,
    A, right hp (left hp (right hp (right hp (right hp (m.R.refl _))))), hA, rfl⟩

theorem ax_eqRefl {x : m.R.Word}
    (hx : g.name x) :
    g.ax hp (eqW hp m x x) := by
  refine Or.inr (Or.inr (Or.inl (Or.inl (?_))))
  exact ⟨x, right hp (left hp (m.R.refl _)), hx, rfl⟩

theorem ax_eqSymm {x y : m.R.Word}
    (hx : g.name x) (hy : g.name y) :
    g.ax hp (impW hp m (eqW hp m x y) (eqW hp m y x)) := by
  refine Or.inr (Or.inr (Or.inl (Or.inr (Or.inl (?_)))))
  exact ⟨x, right hp (left hp (right hp (left hp (m.R.refl _)))), hx,
    y, right hp (left hp (right hp (right hp (m.R.refl _)))), hy, rfl⟩

theorem ax_eqTrans {x y z : m.R.Word}
    (hx : g.name x) (hy : g.name y) (hz : g.name z) :
    g.ax hp (impW hp m (eqW hp m x y) (impW hp m (eqW hp m y z) (eqW hp m x z))) := by
  refine Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inl (?_))))))
  exact ⟨x, right hp (left hp (right hp (left hp (m.R.refl _)))), hx,
    y, right hp (left hp (right hp (right hp (m.R.refl _)))), hy,
    z, right hp (right hp (right hp (left hp (right hp (right hp (m.R.refl _)))))), hz, rfl⟩

theorem ax_den {x y : m.R.Word}
    (hx : g.name x) (hy : g.name y)
    (hxy : x ≠ y) :
    g.ax hp (exW hp m x (eqW hp m x y)) := by
  refine Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inl (?_)))))))
  exact ⟨x, right hp (right hp (left hp (m.R.refl _))), hx,
    y, right hp (right hp (right hp (right hp (right hp (right hp (m.R.refl _)))))), hy,
    hxy, rfl⟩

theorem ax_ax12 {x y A : m.R.Word}
    (hx : g.name x) (hy : g.name y) (hA : g.form A) :
    g.ax hp (impW hp m (eqW hp m x y) (impW hp m (allW hp m y A) (allW hp m x (impW hp m (eqW hp m x y) A)))) := by
  refine Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (?_))))))))
  exact ⟨x, right hp (left hp (right hp (left hp (m.R.refl _)))), hx,
    y, right hp (left hp (right hp (right hp (m.R.refl _)))), hy,
    A, right hp (right hp (right hp (left hp (right hp (right hp (m.R.refl _)))))), hA, rfl⟩

theorem ax_bd {x y A : m.R.Word}
    (hx : g.name x) (hy : g.name y) (hA : g.form A)
    (hxy : x ≠ y) :
    g.ax hp (iffW hp m (bdW hp m x y A) (allW hp m x (impW hp m (leW hp m x y) A))) := by
  refine Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (?_)))))))))
  exact ⟨x, right hp (right hp (right hp (left hp (m.R.refl _)))), hx,
    y, right hp (left hp (right hp (left hp (right hp (m.R.refl _))))), hy,
    A, right hp (left hp (right hp (right hp (m.R.refl _)))), hA,
    hxy, rfl⟩

theorem ax_ind {A : m.R.Word}
    (hA : g.matrix A) :
    g.ax hp (indW hp m A) := by
  refine Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (?_)))))))))
  exact ⟨A, right hp (right hp (right hp (right hp (m.R.refl _)))), hA, rfl⟩

theorem ax_congr_zero {x y : m.R.Word}
    (hx : g.name x) (hy : g.name y) :
    g.ax hp (impW hp m (eqW hp m x y) (impW hp m (zeroW hp m x) (zeroW hp m y))) := by
  refine Or.inr (Or.inr (Or.inr (Or.inl (Or.inl (?_)))))
  exact ⟨x, right hp (left hp (right hp (left hp (m.R.refl _)))), hx,
    y, right hp (left hp (right hp (right hp (m.R.refl _)))), hy, rfl⟩

theorem ax_congr_succL {z x y : m.R.Word}
    (hz : g.name z) (hx : g.name x) (hy : g.name y) :
    g.ax hp (impW hp m (eqW hp m x y) (impW hp m (succW hp m x z) (succW hp m y z))) := by
  refine Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inl (?_))))))
  exact ⟨z, right hp (right hp (right hp (left hp (right hp (right hp (m.R.refl _)))))), hz,
    x, right hp (left hp (right hp (left hp (m.R.refl _)))), hx,
    y, right hp (left hp (right hp (right hp (m.R.refl _)))), hy, rfl⟩

theorem ax_congr_succR {z x y : m.R.Word}
    (hz : g.name z) (hx : g.name x) (hy : g.name y) :
    g.ax hp (impW hp m (eqW hp m x y) (impW hp m (succW hp m z x) (succW hp m z y))) := by
  refine Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inl (?_)))))))
  exact ⟨z, right hp (right hp (right hp (left hp (right hp (left hp (m.R.refl _)))))), hz,
    x, right hp (left hp (right hp (left hp (m.R.refl _)))), hx,
    y, right hp (left hp (right hp (right hp (m.R.refl _)))), hy, rfl⟩

theorem ax_congr_leL {z x y : m.R.Word}
    (hz : g.name z) (hx : g.name x) (hy : g.name y) :
    g.ax hp (impW hp m (eqW hp m x y) (impW hp m (leW hp m x z) (leW hp m y z))) := by
  refine Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inl (?_))))))))
  exact ⟨z, right hp (right hp (right hp (left hp (right hp (right hp (m.R.refl _)))))), hz,
    x, right hp (left hp (right hp (left hp (m.R.refl _)))), hx,
    y, right hp (left hp (right hp (right hp (m.R.refl _)))), hy, rfl⟩

theorem ax_congr_leR {z x y : m.R.Word}
    (hz : g.name z) (hx : g.name x) (hy : g.name y) :
    g.ax hp (impW hp m (eqW hp m x y) (impW hp m (leW hp m z x) (leW hp m z y))) := by
  refine Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (?_)))))))))
  exact ⟨z, right hp (right hp (right hp (left hp (right hp (left hp (m.R.refl _)))))), hz,
    x, right hp (left hp (right hp (left hp (m.R.refl _)))), hx,
    y, right hp (left hp (right hp (right hp (m.R.refl _)))), hy, rfl⟩

theorem ax_congr_addL {z t x y : m.R.Word}
    (hz : g.name z) (ht : g.name t) (hx : g.name x) (hy : g.name y) :
    g.ax hp (impW hp m (eqW hp m x y) (impW hp m (addW hp m x z t) (addW hp m y z t))) := by
  refine Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (?_))))))))))
  exact ⟨z, right hp (right hp (right hp (left hp (right hp (left hp (right hp (m.R.refl _))))))), hz,
    t, right hp (right hp (right hp (left hp (right hp (right hp (m.R.refl _)))))), ht,
    x, right hp (left hp (right hp (left hp (m.R.refl _)))), hx,
    y, right hp (left hp (right hp (right hp (m.R.refl _)))), hy, rfl⟩

theorem ax_congr_addM {z t x y : m.R.Word}
    (hz : g.name z) (ht : g.name t) (hx : g.name x) (hy : g.name y) :
    g.ax hp (impW hp m (eqW hp m x y) (impW hp m (addW hp m z x t) (addW hp m z y t))) := by
  refine Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (?_)))))))))))
  exact ⟨z, right hp (right hp (right hp (left hp (right hp (left hp (left hp (m.R.refl _))))))), hz,
    t, right hp (right hp (right hp (left hp (right hp (right hp (m.R.refl _)))))), ht,
    x, right hp (left hp (right hp (left hp (m.R.refl _)))), hx,
    y, right hp (left hp (right hp (right hp (m.R.refl _)))), hy, rfl⟩

theorem ax_congr_addR {z t x y : m.R.Word}
    (hz : g.name z) (ht : g.name t) (hx : g.name x) (hy : g.name y) :
    g.ax hp (impW hp m (eqW hp m x y) (impW hp m (addW hp m z t x) (addW hp m z t y))) := by
  refine Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (?_))))))))))))
  exact ⟨z, right hp (right hp (right hp (left hp (right hp (left hp (left hp (m.R.refl _))))))), hz,
    t, right hp (right hp (right hp (left hp (right hp (left hp (right hp (m.R.refl _))))))), ht,
    x, right hp (left hp (right hp (left hp (m.R.refl _)))), hx,
    y, right hp (left hp (right hp (right hp (m.R.refl _)))), hy, rfl⟩

theorem ax_congr_mulL {z t x y : m.R.Word}
    (hz : g.name z) (ht : g.name t) (hx : g.name x) (hy : g.name y) :
    g.ax hp (impW hp m (eqW hp m x y) (impW hp m (mulW hp m x z t) (mulW hp m y z t))) := by
  refine Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (?_)))))))))))))
  exact ⟨z, right hp (right hp (right hp (left hp (right hp (left hp (right hp (m.R.refl _))))))), hz,
    t, right hp (right hp (right hp (left hp (right hp (right hp (m.R.refl _)))))), ht,
    x, right hp (left hp (right hp (left hp (m.R.refl _)))), hx,
    y, right hp (left hp (right hp (right hp (m.R.refl _)))), hy, rfl⟩

theorem ax_congr_mulM {z t x y : m.R.Word}
    (hz : g.name z) (ht : g.name t) (hx : g.name x) (hy : g.name y) :
    g.ax hp (impW hp m (eqW hp m x y) (impW hp m (mulW hp m z x t) (mulW hp m z y t))) := by
  refine Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (?_))))))))))))))
  exact ⟨z, right hp (right hp (right hp (left hp (right hp (left hp (left hp (m.R.refl _))))))), hz,
    t, right hp (right hp (right hp (left hp (right hp (right hp (m.R.refl _)))))), ht,
    x, right hp (left hp (right hp (left hp (m.R.refl _)))), hx,
    y, right hp (left hp (right hp (right hp (m.R.refl _)))), hy, rfl⟩

theorem ax_congr_mulR {z t x y : m.R.Word}
    (hz : g.name z) (ht : g.name t) (hx : g.name x) (hy : g.name y) :
    g.ax hp (impW hp m (eqW hp m x y) (impW hp m (mulW hp m z t x) (mulW hp m z t y))) := by
  refine Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (?_))))))))))))))
  exact ⟨z, right hp (right hp (right hp (left hp (right hp (left hp (left hp (m.R.refl _))))))), hz,
    t, right hp (right hp (right hp (left hp (right hp (left hp (right hp (m.R.refl _))))))), ht,
    x, right hp (left hp (right hp (left hp (m.R.refl _)))), hx,
    y, right hp (left hp (right hp (right hp (m.R.refl _)))), hy, rfl⟩

theorem ax_vac_eq {y z x : m.R.Word}
    (hy : g.name y) (hz : g.name z) (hx : g.name x)
    (hxy : x ≠ y) (hxz : x ≠ z) :
    g.ax hp (impW hp m (eqW hp m y z) (allW hp m x (eqW hp m y z))) := by
  refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inl (?_))))))
  exact ⟨y, right hp (left hp (right hp (left hp (m.R.refl _)))), hy,
    z, right hp (left hp (right hp (right hp (m.R.refl _)))), hz,
    x, right hp (right hp (right hp (left hp (m.R.refl _)))), hx,
    ⟨hxy, hxz⟩, rfl⟩

theorem ax_vac_zero {y x : m.R.Word}
    (hy : g.name y) (hx : g.name x)
    (hxy : x ≠ y) :
    g.ax hp (impW hp m (zeroW hp m y) (allW hp m x (zeroW hp m y))) := by
  refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inl (?_)))))))
  exact ⟨y, right hp (left hp (right hp (m.R.refl _))), hy,
    x, right hp (right hp (right hp (left hp (m.R.refl _)))), hx,
    hxy, rfl⟩

theorem ax_vac_succ {y z x : m.R.Word}
    (hy : g.name y) (hz : g.name z) (hx : g.name x)
    (hxy : x ≠ y) (hxz : x ≠ z) :
    g.ax hp (impW hp m (succW hp m y z) (allW hp m x (succW hp m y z))) := by
  refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inl (?_))))))))
  exact ⟨y, right hp (left hp (right hp (left hp (m.R.refl _)))), hy,
    z, right hp (left hp (right hp (right hp (m.R.refl _)))), hz,
    x, right hp (right hp (right hp (left hp (m.R.refl _)))), hx,
    ⟨hxy, hxz⟩, rfl⟩

theorem ax_vac_add {y z t x : m.R.Word}
    (hy : g.name y) (hz : g.name z) (ht : g.name t) (hx : g.name x)
    (hxy : x ≠ y) (hxz : x ≠ z) (hxt : x ≠ t) :
    g.ax hp (impW hp m (addW hp m y z t) (allW hp m x (addW hp m y z t))) := by
  refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inl (?_)))))))))
  exact ⟨y, right hp (left hp (right hp (left hp (left hp (m.R.refl _))))), hy,
    z, right hp (left hp (right hp (left hp (right hp (m.R.refl _))))), hz,
    t, right hp (left hp (right hp (right hp (m.R.refl _)))), ht,
    x, right hp (right hp (right hp (left hp (m.R.refl _)))), hx,
    ⟨hxy, hxz, hxt⟩, rfl⟩

theorem ax_vac_mul {y z t x : m.R.Word}
    (hy : g.name y) (hz : g.name z) (ht : g.name t) (hx : g.name x)
    (hxy : x ≠ y) (hxz : x ≠ z) (hxt : x ≠ t) :
    g.ax hp (impW hp m (mulW hp m y z t) (allW hp m x (mulW hp m y z t))) := by
  refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (?_))))))))))
  exact ⟨y, right hp (left hp (right hp (left hp (left hp (m.R.refl _))))), hy,
    z, right hp (left hp (right hp (left hp (right hp (m.R.refl _))))), hz,
    t, right hp (left hp (right hp (right hp (m.R.refl _)))), ht,
    x, right hp (right hp (right hp (left hp (m.R.refl _)))), hx,
    ⟨hxy, hxz, hxt⟩, rfl⟩

theorem ax_vac_le {y z x : m.R.Word}
    (hy : g.name y) (hz : g.name z) (hx : g.name x)
    (hxy : x ≠ y) (hxz : x ≠ z) :
    g.ax hp (impW hp m (leW hp m y z) (allW hp m x (leW hp m y z))) := by
  refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (?_))))))))))
  exact ⟨y, right hp (left hp (right hp (left hp (m.R.refl _)))), hy,
    z, right hp (left hp (right hp (right hp (m.R.refl _)))), hz,
    x, right hp (right hp (right hp (left hp (m.R.refl _)))), hx,
    ⟨hxy, hxz⟩, rfl⟩

theorem ax_basic {A : Fm} (h : A ∈ T.axioms) :
    g.ax hp (m.R.word (word A)) :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨A,h,rfl⟩))))

end Syntax
end SIT.FragCheck.Pattern

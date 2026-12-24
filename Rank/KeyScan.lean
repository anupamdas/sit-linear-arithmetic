import Rank.Recent
import Rank.Pair

/-!
# Sharpness of all the variable key tests
-/

namespace Rank.Engine

open SIT SIT.FragBuss SIT.FragDef SIT.Semantics Blocks.Parser
noncomputable section
variable {m : Engine} {A : Type} [Variables m A] {t i j v d : A → m.X}


theorem Local.recent (r : m.Page)
    (hi : m.Local i) (hj : m.Local j) (hd : m.Local d) :
    m.Scan (fun x => r.recent (i x) (j x) (d x)) := by
  have a := hi.lift (B := m.X)
  have b := hj.lift (B := m.X)
  have c := hd.lift (B := m.X)
  have a' := a.lift (B := m.X)
  have b' := b.lift (B := m.X)
  have c' := c.lift (B := m.X)
  read_all [Region.recent,Region.fill,Language.nibble,Language.shorter,Language.digitRange]
  scanning

theorem Local.keyAt (r : m.Page) (ht : m.Local t) (hj : m.Local j) (hv : m.Local v) :
    m.Scan (fun x => r.keyAt (t x) (j x) (v x)) := by
  have a := ht.lift (B := m.X)
  have b := hj.lift (B := m.X)
  have c := hv.lift (B := m.X)
  read_all [Region.keyAt,Language.boundary]
  apply Local.ex (Local.fixed _)
  apply Scan.and
  · scanning
  apply Scan.and
  · scanning
  apply Local.read <;> scanning

theorem Local.keyStep (r : m.Page) (hi : m.Local i) (ht : m.Local t) (hj : m.Local j) :
    m.Scan (fun x => r.keyStep (i x) (t x) (j x)) := by
  have a := (hi.lift (B := m.X)).lift (B := m.X)
  have b := (hj.lift (B := m.X)).lift (B := m.X)
  have c := (ht.lift (B := m.X)).lift (B := m.X)
  read_all [Language.allOf,Language.oneOf,Language.every,Language.any,List.foldr_cons,List.foldr_nil,id_eq,Region.keyStep]
  apply Local.ex (Local.fixed _)
  apply Scan.and (by scanning)
  apply Local.ex (Local.fixed _)
  apply Scan.and (by scanning)
  apply Scan.and
  · apply Local.keyAt <;> scanning
  apply Scan.and
  · apply Local.recent <;> scanning
  apply Local.keyAt
  · exact c
  · scanning
  apply Local.cantor <;> scanning

theorem Local.key (r : m.Page) (hi : m.Local i) (hd : m.Local d) :
    m.Scan (fun x => r.key (i x) (d x)) := by
  have a := (hi.lift (B := m.X)).lift (B := m.X)
  have b := hd.lift (B := m.X)
  read_all [Language.allOf,Language.oneOf,Language.every,Language.any,List.foldr_cons,List.foldr_nil,id_eq,Region.key]
  apply Local.ex (Local.fixed _)
  apply Scan.and (by scanning)
  apply Scan.and
  · apply Local.keyAt <;> scanning
  apply Scan.and
  · apply Local.all (Local.fixed _)
    apply Scan.imp (by scanning)
    apply Local.keyStep <;> scanning
  · apply Local.keyAt <;> scanning


end
end Rank.Engine


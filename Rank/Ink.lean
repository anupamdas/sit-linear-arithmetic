import Rank.CopyAxioms

/-!
# References to earlier separators, private premises and exports
-/

namespace Rank.Engine

open SIT SIT.FragBuss SIT.FragDef SIT.Semantics SIT.Words Blocks.Parser Blocks.Plain Rank.Engine
open scoped SIT.Sharp
noncomputable section
variable {m : Engine} {r : m.Page} {I J : m.Source} {c : Blocks.Plain.Channel} {a b d i j k n p q t u v w x y z : m.X} {σ : ℕ → m.X} {U : Theory} {s l e : m.Pos} {δ : Tok} {ρ : ℕ → m.Pos}


open Blocks.Plain SIT.Words

def Begin (p i : m.X) :=
  i=0 ∨ ∃ j, j+1=i ∧ m.lang.token p j .sep

theorem beg (l : i ≤ m.R.len I.p) : I.beginning i ↔ Begin I.p i := by
  read_terms [Input.beginning,inside l,Begin]
  refine or_congr Iff.rfl (exists_congr fun j => ?_)
  exact ⟨And.right,fun e => ⟨(lt_add_one j).trans_eq e.1,e⟩⟩

theorem early (h : i ≤ m.R.len r.p) {F : m.Pos → Prop} :
    r.earlier i F ↔ ∃ t, t < i ∧ ∃ d, d < t ∧
      r.line ⟨d,t⟩ ∧ (r.b ≤ d ∨ r.marks t) ∧ F ⟨d,t⟩ := by
  rw [Region.earlier,inside h]
  refine exists_congr fun t => and_congr_right fun f => ?_
  read_terms [Language.allOf,Language.oneOf,Language.every,Language.any,List.foldr_cons,List.foldr_nil,id_eq,inside (f.le.trans h)]

structure Ink (I J : m.Source) (a n : m.X) (U : Theory) : Prop where
  copy : Copy I.p J.p a n
  room : 4*(a+n)+1 ≤ m.R.len J.p
  left : Begin J.p a
  public : Print.Flag J a
  mask : ∀ i, i < n → (J.marks (a+i) ↔ I.marks i)
  rows : ∀ c, Coincide (I.table c) (J.table c) 0 (32*a) (32*n)
  groups : ∀ c, Coincide (I.groups c) (J.groups c) 0 (32*a) (32*n)
  pages : ∀ c, Coincide (I.pages c) (J.pages c) 0 (32*a) (32*n)
  states : ∀ s k, k ≤ U.level → ∀ i, i < n →
    (Sharp.Bit m.R (J.state s k) (a+i) ↔ Sharp.Bit m.R (I.state s k) i)

namespace Ink
variable (v' : Ink I J a n U)
include v'


theorem start (b : i ≤ n) (e : I.beginning i) : J.beginning (a+i) := by
  rcases (beg (b.trans v'.copy.lo)).mp e with rfl|⟨j,rfl,f⟩
  · rw [add_zero]; exact (beg (le_self_add.trans v'.copy.hi)).mpr v'.left
  · rw [← add_assoc]
    exact (beg (by counting [v'.copy.hi])).mpr (.inr
      ⟨_,rfl,(v'.copy.token (step_iff.mp b) _).mpr f⟩)

theorem line (b : s.stop < n) (e : I.line s) : J.line (atOffset a s) := by
  rw [Input.line,all_cons,all_cons,all_cons,all_cons,all_nil,and_true] at e ⊢
  have l : s.start < s.stop := e.1
  refine ⟨(offset_live ..).mpr l,v'.start (l.trans b).le e.2.1,
    (v'.copy.token b _).mpr e.2.2.1,?_⟩
  exact (v'.copy.window b.le (i := s.start)
    (H := fun i => m.lang.neg (m.lang.token J.p i .sep))
    (F := fun i => m.lang.neg (m.lang.token I.p i .sep))
    (fun _ _ h => not_congr (v'.copy.token (h.trans b) _))).mpr e.2.2.2

theorem earlier (e : r.toInput=I) (b : i ≤ n) {F H : m.Pos → Prop}
    (g : ∀ t, t.start < t.stop → t.stop < i → F t → H (atOffset a t))
    (l : r.earlier i F) : (relocate r J a).earlier (a+i) H := by
  subst I
  obtain ⟨t,f,d,u,h,j,c⟩ := (early (b.trans v'.copy.lo)).mp l
  refine (early (r := relocate r J a) (by change a+i ≤ m.R.len J.p; counting [v'.copy.hi])).mpr
    ⟨a+t,by counting,a+d,by counting,v'.line (s := ⟨d,t⟩) (f.trans_le b) h,?_,g _ u f c⟩
  exact j.imp (fun s => add_le_add_left s _) ((v'.mask _ (f.trans_le b)).mpr)


end Ink


end
end Rank.Engine


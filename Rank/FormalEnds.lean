import Rank.Bundle

/-!
# Recovering one complete marked region in polynomial induction
-/

namespace Rank.Engine

open SIT SIT.FragBuss SIT.FragDef SIT.Semantics SIT.Words Blocks.Parser Blocks.Plain Rank.Engine
open scoped SIT.Sharp
noncomputable section
variable {m : Engine} {r : m.Page} {I J : m.Source} {c : Blocks.Plain.Channel} {a b d i j k n p q t u v w x y z : m.X} {σ : ℕ → m.X} {U : Theory} {s l e : m.Pos} {δ : Tok} {ρ : ℕ → m.Pos}


open Blocks.Plain SIT.Words

theorem firstMark (b : i ≤ m.R.len I.p) :
    I.firstInBlock i ↔ Print.Flag I i := by
  read_terms [Input.firstInBlock,inside b,Print.Flag]
  exact or_congr Iff.rfl (exists_congr fun j =>
    ⟨And.right,fun t => ⟨(lt_add_one j).trans_eq t.1,t⟩⟩)

structure EndAt (I : m.Source) (i : m.X) (r : m.Page) : Prop where
  inp : r.toInput=I
  setup : Setup r
  sep : m.lang.token I.p i .sep
  left : Print.Flag I r.b
  openAt : ∀ j, r.b ≤ j → j < i → ¬ I.marks j
  eq : r.top=i+1
  counters : ∀ c, r.counters c

theorem EndAt.send (f : EndAt I i r) (l : r.lines U) : I.ending U i := by
  obtain ⟨I',b,t,c,j,o⟩ := r
  obtain ⟨rfl,s,x,y,w,q,g⟩ := f
  have k : b+t=i+1 := q
  have u : 3 ≤ t := s.size
  have e : 4*(b+t)+1 ≤ m.R.len I'.p := s.room
  have h : i+1 ≤ m.R.len I'.p := by counting [nn b]
  rw [Input.ending,up (le_self_add.trans h),lsucc]
  refine ⟨b,by counting,?_⟩
  rw [up h]
  refine ⟨t,by counting [nn b],?_⟩
  rw [all_cons,all_cons,all_cons,all_cons,all_cons,all_nil,and_true,
    firstMark (show b ≤ m.R.len I'.p by counting),windowL]
  refine ⟨x,y,fun a _ e v => w a v e,k,c,s.hroom,j,s.groom,o,s.proom,?_⟩
  change Region.ok (L := m.lang) ⟨I',b,t,c,j,o⟩ U
  rw [Region.ok,all_cons,all_cons,all_cons,all_nil,and_true,Print.channels_iff]
  exact ⟨s.shape,g,l⟩

theorem Bundle.endAt (f : Bundle I U n) (b : i < n) (e : I.ending U i) :
    ∃ r, EndAt I i r ∧ r.lines U := by
  have z := (step b).trans f.low
  rw [Input.ending,up (le_self_add.trans z),lsucc] at e
  obtain ⟨u,d,t⟩ := e
  rw [up z] at t
  obtain ⟨v,h,q⟩ := t
  rw [all_cons,all_cons,all_cons,all_cons,all_cons,all_nil,and_true,
    firstMark (d.trans (le_self_add.trans z)),windowL] at q
  obtain ⟨x,y,p,k,c,_,j,l,o,g,s⟩ := q
  let r : m.Page := ⟨I,u,v,c,j,o⟩
  change u+v=i+1 at k
  have a : 4*(u+v)+1 ≤ m.R.len I.p := by rw [k,f.len]; counting
  rw [Region.ok,all_cons,all_cons,all_cons,all_nil,and_true,Print.channels_iff] at s
  exact ⟨r,⟨rfl,(shape_iff (h.trans z) l g a).mp s.1,x,y,fun t d e =>
    p t (e.le.trans (le_self_add.trans z)) e d,k,s.2.1⟩,s.2.2⟩


end
end Rank.Engine


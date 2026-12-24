import Rank.Moves

/-!
# Numerical proof witnesses in the lower theory
-/

namespace Rank.Engine

open SIT SIT.FragBuss SIT.FragDef SIT.Semantics SIT.Words Blocks.Parser Blocks.Plain Rank.Engine
open scoped SIT.Sharp
noncomputable section
variable {m : Engine} {r : m.Page} {I J : m.Source} {c : Blocks.Plain.Channel} {a b d i j k n p q t u v w x y z : m.X} {σ : ℕ → m.X} {U : Theory} {s l e : m.Pos} {δ : Tok} {ρ : ℕ → m.Pos}


open Blocks.Plain SIT.Words

structure Limits (I : m.Source) (U : Theory) (n : m.X) : Prop where
  mask : m.R.len I.mask ≤ n
  rows : ∀ c, m.R.len (I.table c) ≤ 32*n
  groups : ∀ c, m.R.len (I.groups c) ≤ 32*n
  pages : ∀ c, m.R.len (I.pages c) ≤ 32*n
  states : ∀ s k, k ≤ U.level → m.R.len (I.state s k) ≤ n

theorem limits :
    I.sizeLimits U n ↔ Limits I U n := by
  rw [Input.sizeLimits,all_cons,all_cons,all_cons,all_nil,and_true,lle,allL,allL]
  simp only [allL,lle,scaleL,Nat.cast_ofNat,List.forall_mem_cons,List.not_mem_nil,
    false_implies,implies_true,and_true,List.mem_range,Nat.lt_succ_iff]
  constructor
  · rintro ⟨l,x,d⟩
    have f c := x c (by cases c <;> simp [channels])
    refine ⟨l,fun c => (f c).1,fun c => (f c).2.1,fun c => (f c).2.2,?_⟩
    intro s k b
    cases s
    · exact (d k b).2
    · exact (d k b).1
  exact fun z => ⟨z.mask,fun c _ => ⟨z.rows c,z.groups c,z.pages c⟩,
    fun k b => ⟨z.states true k b,z.states false k b⟩⟩

def CleanAt (I : m.Source) (n : m.X) : Prop :=
  ∀ i, i < n → ∃ d, d ≤ 13 ∧ m.lang.nibble I.p i d

structure Bundle (I : m.Source) (U : Theory) (n : m.X) : Prop where
  len : m.R.len I.p = 4*n+1
  big : 3 ≤ n
  limits : Limits I U n
  good : CleanAt I n

theorem Bundle.low (f : Bundle I U n) : n ≤ m.R.len I.p := by
  counting [f.len,f.big]

theorem Bundle.small (f : Bundle I U n) : Small n :=
  (length_small I.p).mono f.low

theorem Bundle.clean (f : Bundle I U n) (e : r.toInput = I) (b : r.top ≤ n) :
    Clean r := by
  subst I
  exact fun i l => f.good _ ((add_lt_add_left l r.b).trans_le b)

structure Export (I : m.Source) (s : m.Pos) (x : m.X) : Prop where
  line : I.line s
  mark : I.marks s.stop
  spells : s.spells I.p x

theorem bare (g : I.line s) : s.start < s.stop ∧ I.beginning s.start ∧
    m.lang.token I.p s.stop .sep ∧
    m.lang.window I.p s.start s.stop (fun i => m.lang.neg (m.lang.token I.p i .sep)) := by
  rw [Input.line,all_cons,all_cons,all_cons,all_cons,all_nil,and_true] at g
  exact g

def Finishes (I : m.Source) (n x : m.X) := ∃ s : m.Pos, s.stop+1=n ∧ Export I s x

theorem finishes (b : n ≤ m.R.len I.p) : I.last n ↔ Finishes I n I.a := by
  rw [Input.last,inside b]
  constructor
  · rintro ⟨i,l,h⟩
    rw [all_cons,all_cons,all_cons,all_nil,and_true,inside (l.le.trans b)] at h
    obtain ⟨e,d,j,_,u⟩ := h
    exact ⟨⟨j,i⟩,e,((bothL ..).mp u).1,d,((bothL ..).mp u).2⟩
  rintro ⟨s,rfl,t⟩
  refine ⟨_,lt_add_one s.stop,?_⟩
  rw [all_cons,all_cons,all_cons,all_nil,and_true,inside (le_self_add.trans b)]
  exact ⟨rfl,t.mark,_,(bare t.line).1,(bothL ..).mpr ⟨t.line,t.spells⟩⟩

def SignedOff (I : m.Source) (U : Theory) (n : m.X) :=
  ∀ i, i < n → I.marks i → I.ending U i

structure Packet (I : m.Source) (U : Theory) (n : m.X) extends Bundle I U n where
  last : Finishes I n I.a
  checked : SignedOff I U n

theorem packets : I.proof U ↔ ∃ n, Packet I U n := by
  read_terms [Language.allOf,Language.oneOf,Language.every,Language.any,List.foldr_cons,List.foldr_nil,id_eq,Input.proof,someL,Language.hasLength,limits]
  have check (n : m.X) (v : n ≤ m.R.len I.p) (d : m.R.len I.p = 4*n+1)
      (e : 3 ≤ n) : I.scan U n ↔ CleanAt I n ∧ SignedOff I U n := by
    have b : 13 ≤ m.R.len I.p := by counting
    read_terms [Input.scan,before v,up b]
    exact ⟨fun q => ⟨fun _ l => (q _ l).1,fun _ l => (q _ l).2⟩,
      fun q _ l => ⟨q.1 _ l,q.2 _ l⟩⟩
  constructor
  · rintro ⟨n,v,d,b,l,z,f⟩
    obtain ⟨g,h⟩ := (check n v d b).mp f
    exact ⟨n,⟨d,b,l,g⟩,(finishes v).mp z,h⟩
  rintro ⟨n,p⟩
  exact ⟨n,p.low,p.len,p.big,p.limits,(finishes p.low).mpr p.last,
    (check n p.low p.len p.big).mpr ⟨p.good,p.checked⟩⟩


end
end Rank.Engine


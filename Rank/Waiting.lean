import Rank.Joined
import Blocks.Ticket

/-!
# A checked singleton with only its incoming inference left to supply
-/

namespace Rank.Engine

open SIT SIT.FragBuss SIT.FragDef SIT.Semantics SIT.Words Blocks.Parser Blocks.Plain Rank.Engine
open scoped SIT.Sharp
noncomputable section
variable {m : Engine} {r : m.Page} {I J : m.Source} {c : Blocks.Plain.Channel} {a b d i j k n p q t u v w x y z : m.X} {σ : ℕ → m.X} {U : Theory} {s l e : m.Pos} {δ : Tok} {ρ : ℕ → m.Pos}


open Blocks.Plain SIT.Words

structure Waiting (r : m.Page) (U : Theory) (i : m.X) : Prop where
  bundle : Bundle r.toInput U r.m
  start : r.b = 0
  size : r.m = i+1
  setup : Setup r
  counters : ∀ c, r.counters c
  mask : ∀ j, j < r.m → (r.marks j ↔ j=i)
  numbered : r.numbered ⟨0,i⟩ 0
  spells : (Span.mk (L := m.lang) 0 i).spells r.p r.a
  parsed : r.parsed U ⟨0,i⟩
  blank : r.blank U i

theorem ticket_iff : ticket U r i ↔ Waiting r U i := by
  simp only [ticket,Print.channels_iff]
  read_terms [Language.allOf,Language.oneOf,Language.every,Language.any,List.foldr_cons,List.foldr_nil,id_eq,ticket,Language.hasLength,limits,Print.channels_iff]
  have caps (l : m.R.len r.p = 4*r.m+1) :
      r.m ≤ m.R.len r.p := by counting [nn r.m]
  have digits (l : m.R.len r.p = 4*r.m+1) (b : 3 ≤ r.m) :
      (m.lang.before r.p r.m fun i => m.lang.up r.p 13 (m.lang.nibble r.p i)) ↔
        CleanAt r.toInput r.m := by
    rw [before (caps l)]
    simp only [up (show 13 ≤ m.R.len r.p by counting)]
    rfl
  constructor
  · rintro ⟨b,h,l,j,t,s,x,g,p,w,d,z,a,k⟩
    have e : 4*(r.b+r.m)+1 ≤ m.R.len r.p := by rw [b,zero_add,l]
    have c := (shape_iff (caps l) j t e).mp s
    exact ⟨⟨l,c.size,x,(digits l c.size).mp p⟩,b,h,c,g,
      (before (caps l) _).mp w,d,z,a,k⟩
  intro q
  have h := q.bundle
  exact ⟨q.start,q.size,h.len,q.setup.groom,q.setup.proom,q.setup.shape,h.limits,q.counters,
    (digits h.len h.big).mpr h.good,(before h.low _).mpr q.mask,q.numbered,q.spells,
    q.parsed,q.blank⟩

namespace Waiting
variable (f : Waiting r U i)
include f

theorem hi : i < r.m := step_iff.mp f.size.ge
theorem top : r.top=i+1 := by rw [Engine.top,f.start,zero_add,f.size]

theorem line : r.line ⟨0,i⟩ := by
  have u := f.numbered
  rw [Region.numbered,all_cons] at u
  exact u.1

theorem endAt : EndAt r.toInput i r := by
  refine ⟨rfl,f.setup,(bare f.line).2.2.1,.inl f.start,?_,f.top,f.counters⟩
  intro j _ b x
  exact b.ne ((f.mask j (b.trans f.hi)).mp x)

theorem last : Finishes r.toInput r.m r.a :=
  ⟨⟨0,i⟩,f.size.symm,f.line,(f.mask _ f.hi).mpr rfl,f.spells⟩

end Waiting


end
end Rank.Engine


import Blocks.Direct

/-!
# A numerical certificate for one line awaiting its justification

This predicate occurs only in the metaproof of closure under the two rules.
It gives a way to transfer the single standard block and all of its parsing
tapes in one application of bounded absoluteness.
-/
namespace Blocks.Parser
open SIT SIT.FragBuss SIT.Semantics

def ticket {L : Language} (U : Theory) (r : Region L) (i : L.N) :=
  let u : Span L := ⟨L.zero,i⟩
  L.allOf [L.eq r.b L.zero,L.eq r.m (L.succ i),L.hasLength r.p r.m,
    L.le r.group (L.len r.p), L.le r.page (L.len r.p),
    r.shape,r.sizeLimits U r.m,L.every channels r.counters,
    L.before r.p r.m (fun j => L.up r.p (L.num 13) (L.nibble r.p j)),
    L.before r.p r.m (fun j => L.iff (r.marks j) (L.eq j i)),
    r.numbered u L.zero,u.spells r.p r.a,r.parsed U u,r.blank U i]

variable {D : Type} {R : Ops D}

theorem Scope.ticket {e : Scope R} {r₀ r₁ i₀ i₁} (U : Theory) (r : e.Area r₀ r₁)
    (i : e.Num i₀ i₁) :
    e.BoolQ (Parser.ticket U r₀ i₀) (Parser.ticket U r₁ i₁) := by
  unfold Parser.ticket
  have t := span (zero e) i
  refine both (eq r.b (zero e)) ?_
  refine both (eq r.m (succ i)) ?_
  refine both (hasLength r.data.p r.m) ?_
  refine both (le r.group (len r.data.p)) ?_
  refine both (le r.page (len r.data.p)) ?_
  refine both (shape r) ?_
  refine both (sizeLimits r.data U r.m) ?_
  refine both (every channels (counters r)) ?_
  refine both ?_ ?_
  · apply before r.data.p r.m
    intro j
    apply up (r.data.p.lift j) (num _ _)
    intro d
    exact nibble ((r.data.p.lift j).lift d) ((arg e j).lift d) (arg _ d)
  refine both ?_ ?_
  · apply before r.data.p r.m
    intro j
    exact iff (marks (r.data.lift j) (arg e j)) (eq (arg e j) (i.lift j))
  refine both (numbered r t (zero _)) ?_
  refine both (spells t r.data.p r.data.a) ?_
  exact both (parsed r U t) (both (blank r U i) (tt _))

abbrev Natural := model FragBuss.standard

def numbers (L : Language) (r : Region Natural) : Region L :=
  ⟨⟨L.num r.p,L.num r.a,fun j => L.num (r.tapes j)⟩,
    L.num r.b,L.num r.m,L.num r.h,L.num r.group,L.num r.page⟩

theorem Scope.numbers (e : Scope R) (r : Region Natural) :
    e.Area (Parser.numbers written r) (Parser.numbers (model R) r) :=
  ⟨⟨num _ _,num _ _,fun _ => num _ _⟩,num _ _,num _ _,num _ _,num _ _,num _ _⟩

theorem Scope.standardNum (e : Scope FragBuss.standard) (i : Nat) :
    e.Num (written.num i) i := by
  induction i with
  | zero => exact zero e
  | succ i ih => exact succ ih

theorem Scope.standardArea (e : Scope FragBuss.standard) (r : Region Natural) :
    e.Area (Parser.numbers written r) r :=
  ⟨⟨standardNum _ _,standardNum _ _,fun _ => standardNum _ _⟩,
    standardNum _ _,standardNum _ _,standardNum _ _,standardNum _ _,standardNum _ _⟩

theorem absolute {q : Query} {p t : Prop} (b : R.Basic)
    (l : (Scope.mk 0 (fun _ => 0) : Scope FragBuss.standard).BoolQ q p)
    (u : (Scope.mk 0 ((Ground.canon b).emb ∘ fun _ => 0) : Scope R).BoolQ q t) :
    t ↔ p := by
  have v := Scheme.bounded (Scheme.mk 0 (q 0).val (q 0).property)
  exact u.symm.trans ((Ground.bounded b (Ground.canon b) v _).trans l)

theorem ticket_absolute (b : R.Basic) (U : Theory) (r : Region Natural) (i : Nat) :
    ticket U (numbers (model R) r) ((model R).num i) ↔ ticket U r i :=
  absolute b (Scope.ticket U (Scope.standardArea _ r) (Scope.standardNum _ _))
    (Scope.ticket U (Scope.numbers _ r) (Scope.num _ _))

end Blocks.Parser


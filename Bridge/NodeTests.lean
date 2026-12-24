import Bridge.View

/-!
# Constructor graphs over the interpreted domain

Every listed argument, including the output, belongs to the interpretation.
Only the graph constants change, so each child slot still occurs once.
-/
namespace SIT.Sharp.Recast.Node
open Semantics Words
noncomputable section
variable [View]

abbrev Property := ∀ m : Outside, Val m.D → Prop

structure Graph (l : List Nat) (P : Property) where
  body : Fm
  wf : body.WF
  fresh : ∀ j, j ∉ l → body.Fresh j
  sat : ∀ m σ, m.M.sat σ body ↔ P m σ

def interpret {l : List Nat} {P : Sharp.Node.Property} {Q : Property}
    (g : Sharp.Node.Graph l P)
    (e : ∀ m : Outside, ∀ σ : Val m.D,
      (∃ τ, (∀ i ∈ l, m.v (τ i) = σ i) ∧ P m.J τ) ↔ Q m σ) : Graph l Q where
  body := View.guard l g.body
  wf := View.wf l _ g.wf
  fresh j h := View.fresh _ _ _ h (g.fresh j h)
  sat m σ := (View.sat m _ _ g.wf g.fresh σ).trans ((exists_congr
    (fun τ => and_congr_right fun _ => g.sat m.J τ)).trans (e m σ))

abbrev Test := Sharp.Node.Test
def coded (P : Test) : Property := fun m σ =>
  ∃ w : m.J.R.Word, m.v w.code = σ 0 ∧ P m.J w

def unaryGraph (P : Test) (h : Matcher.Definable P) : Graph [0] (coded P) :=
  interpret (Sharp.Node.unaryGraph _ h) (by
    intro m σ
    constructor
    · rintro ⟨τ,e,w,u,p⟩
      exact ⟨w,u.symm ▸ e 0 (by decide),p⟩
    · rintro ⟨w,e,p⟩
      exact ⟨fun _ => w.code,by simpa,_,rfl,p⟩)

def isForm : Graph [0] (coded Grammar.tallies.form) :=
  unaryGraph _ (fun hw => Grammar.tallies.form_def hw)

def isName : Graph [0] (coded fun _ a => a.isName) :=
  unaryGraph _ (fun hw => hw.isName)

def isMatrix : Graph [0] (coded fun m => (Syntax.exam m).matrix) :=
  unaryGraph _ Syntax.defined.matrix

def G1 (d : Tok) : Property := fun m σ =>
  ∃ a : m.J.R.Word, m.v a.code = σ 2 ∧ m.v (m.J.R.word [d] ⋄ a).code = σ 0
def G2 (d : Tok) : Property := fun m σ =>
  ∃ a b : m.J.R.Word, m.v a.code = σ 2 ∧ m.v b.code = σ 3 ∧
    m.v (m.J.R.word [d] ⋄ a ⋄ b).code = σ 0
def G3 (d : Tok) : Property := fun m σ =>
  ∃ a b c : m.J.R.Word, m.v a.code = σ 2 ∧ m.v b.code = σ 3 ∧ m.v c.code = σ 4 ∧
    m.v (m.J.R.word [d] ⋄ a ⋄ b ⋄ c).code = σ 0

def ctor1 (d : Tok) : Graph [0,2] (G1 d) :=
  interpret (Sharp.Node.ctor1 d) (by
    intro m σ
    constructor
    · rintro ⟨τ,e,a,u,r⟩
      exact ⟨a,by rw [u,e 2 (by decide)],by rw [r,e 0 (by decide)]⟩
    · rintro ⟨a,e,r⟩
      exact ⟨fun i => if i=2 then a.code else (m.J.R.word [d] ⋄ a).code,
        by simp [e,r],_,rfl,rfl⟩)

def ctor (d : Tok) : Graph [0,2,3] (G2 d) :=
  interpret (Sharp.Node.ctor d) (by
    intro m σ
    constructor
    · rintro ⟨τ,e,a,b,u,v,r⟩
      exact ⟨a,b,by rw [u,e 2 (by decide)],by rw [v,e 3 (by decide)],by rw [r,e 0 (by decide)]⟩
    · rintro ⟨a,b,e,f,r⟩
      exact ⟨fun i => if i=2 then a.code else if i=3 then b.code else (m.J.R.word [d] ⋄ a ⋄ b).code,
        by simp [e,f,r],_,_,rfl,rfl,rfl⟩)

def ctor3 (d : Tok) : Graph [0,2,3,4] (G3 d) :=
  interpret (Sharp.Node.ctor3 d) (by
    intro m σ
    constructor
    · rintro ⟨τ,e,a,b,c,u,v,w,r⟩
      exact ⟨a,b,c,by rw [u,e 2 (by decide)],by rw [v,e 3 (by decide)],
        by rw [w,e 4 (by decide)],by rw [r,e 0 (by decide)]⟩
    · rintro ⟨a,b,c,e,f,g,r⟩
      exact ⟨fun i => if i=2 then a.code else if i=3 then b.code else
          if i=4 then c.code else (m.J.R.word [d] ⋄ a ⋄ b ⋄ c).code,
        by simp [e,f,g,r],_,_,_,rfl,rfl,rfl,rfl⟩)

end
end SIT.Sharp.Recast.Node


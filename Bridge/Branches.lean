import Bridge.Label

/-!
# Axioms independent of the induction diagram and the polynomial diagram
-/
namespace SIT.Sharp.Recast
open Words ModelSchema FragCheck.Pattern
open Blocks.Parser (polynomial inductionCase queries)
noncomputable section
variable {m : World} {a : m.R.Word}

def logic (m : World) : Matcher.Syntax m :=
  ⟨(Syntax.exam m).form,(Syntax.exam m).name,fun _ => False⟩

set_option maxHeartbeats 2000000 in
theorem logical (v : (logic m).ax hasWords a) : (labels m).ax a := by
  apply exact_ax.mpr
  rcases v with h | h | (h|h|h|h|h|h|⟨_,_,z,_⟩) | h | h | h
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr (.inl (.inl h)))
  · exact .inr (.inr (.inl (.inr (.inl h))))
  · exact .inr (.inr (.inl (.inr (.inr (.inl h)))))
  · exact .inr (.inr (.inl (.inr (.inr (.inr (.inl h))))))
  · exact .inr (.inr (.inl (.inr (.inr (.inr (.inr (.inl h)))))))
  · exact .inr (.inr (.inl (.inr (.inr (.inr (.inr (.inr (.inl h))))))))
  · exact False.elim z
  · exact .inr (.inr (.inr (.inl h)))
  · exact .inr (.inr (.inr (.inr (.inl h))))
  · exact .inr (.inr (.inr (.inr (.inr h))))

def scheme (a : m.R.Word) :=
  Matcher.expr m (extend (fun _ => m.R.word []) a) (Blocks.Parser.polynomial (.arg 0))

theorem polynomial_intro (h : (Syntax.exam m).matrix a) : (labels m).ax (scheme a) := by
  have occ := Matcher.expr_contains m (extend (fun _ => m.R.word []) a) 0
    (Blocks.Parser.polynomial (.arg 0)) (by decide)
  exact .inr (.inr (.inl (.inr (.inr (.inr (.inr (.inr (.inr
    ⟨a,Matcher.occurs_code occ,h,rfl⟩))))))))

def other : Query :=
  .either eqReflCase
  (.either eqSymmCase
  (.either eqTransCase
  (.either denCase
  (.either ax12Case
  (.either bdCase (inductionCase .pind))))))

theorem fixed {A : Fm} (ha : Blocks.S.ax A) :
    (labels m).ax (m.R.word (word A)) :=
  ((anchor m).ax (m.R.word_code _)).mpr ⟨_,rfl,ha⟩

end
end SIT.Sharp.Recast


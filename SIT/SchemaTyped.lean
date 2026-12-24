import SIT.MatrixTyped
import SIT.SchemaFixed
import SIT.TypedDef
import SIT.ModelChild

/-! Axiom formation and marking for the sorted internal-word parser. -/
namespace SIT.Scan.Grammar.Tallies
open ModelSchema Printed MatrixScan ModelMark
open Param (Model)
variable (T : Tallies) (m : Model)

theorem formationLaws : Formation (T.form m) where
  eq := by
    intro x y hx hy
    exact (tag_form_iff .eq (by decide)).mpr ⟨x,y,rfl,hx,y,_,(rightId y).symm,hy,rfl⟩
  zero := by
    intro x hx
    exact (tag_form_iff .zero (by decide)).mpr ⟨x,_,(rightId x).symm,hx,rfl⟩
  succ := by
    intro x y hx hy
    exact (tag_form_iff .succ (by decide)).mpr ⟨x,y,rfl,hx,y,_,(rightId y).symm,hy,rfl⟩
  le := by
    intro x y hx hy
    exact (tag_form_iff .le (by decide)).mpr ⟨x,y,rfl,hx,y,_,(rightId y).symm,hy,rfl⟩
  add := by
    intro x y z hx hy hz
    exact (tag_form_iff .add (by decide)).mpr
      ⟨x,y ⋄ z,assoc ..,hx,y,z,rfl,hy,z,_,(rightId z).symm,hz,rfl⟩
  mul := by
    intro x y z hx hy hz
    exact (tag_form_iff .mul (by decide)).mpr
      ⟨x,y ⋄ z,assoc ..,hx,y,z,rfl,hy,z,_,(rightId z).symm,hz,rfl⟩
  imp := by
    intro a b ha hb
    exact (tag_form_iff .imp (by decide)).mpr ⟨a,b,rfl,ha,b,_,(rightId b).symm,hb,rfl⟩
  iff := by
    intro a b ha hb
    exact (tag_form_iff .iff (by decide)).mpr ⟨a,b,rfl,ha,b,_,(rightId b).symm,hb,rfl⟩
  neg := by
    intro a ha
    exact (tag_form_iff .neg (by decide)).mpr ⟨a,_,(rightId a).symm,ha,rfl⟩
  all := by
    intro x a hx ha
    exact (tag_form_iff .all (by decide)).mpr ⟨x,a,rfl,hx,a,_,(rightId a).symm,ha,rfl⟩
  bd := by
    intro x y a hx hy ha
    exact (tag_form_iff .bd (by decide)).mpr
      ⟨x,y ⋄ a,assoc ..,hx,y,a,rfl,hy,a,_,(rightId a).symm,ha,rfl⟩

theorem ax_form {w : m.R.Word} (h : (syntaxTests m (T.form m)).ax w) :
    T.form m w := (T.formationLaws m).ax h

theorem ax_proves {w : m.R.Word} (h : (syntaxTests m (T.form m)).ax w) :
    UniformB.Proves (fun s => (syntaxTests s (T.form s)).labels) m w :=
  UniformB.Proves.of_ax (T.ax_form m h) (T.ax_form m h).1.1.clean h

def markGrammar : ModelMark.Grammar where
  form s t w := s.M.le (cap w) t ∧ T.form s w
  unambiguous := fun hx hy => hx.2.prefix hy.2
  defined := T.form_def

end SIT.Scan.Grammar.Tallies

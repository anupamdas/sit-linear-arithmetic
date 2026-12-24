import Bridge.DescriptionData
import Bridge.BuildExact

/-! # Exact entries at standard lines of an arbitrary accepted proof -/
namespace SIT.Sharp.Recast.Build.Data
variable [View]
open Words
variable {m : World} {p v : m.R.Word} {d : Nat} {W : List Nat}

theorem get_standard (u : Data p d W) (A : Fm) (depth : A.len ≤ d)
    (printed : m.stream.member p (m.R.word (word A))) :
    u.get (m.R.word (word A)) (m.R.word (word (Node.desc W A))) := by
  obtain ⟨v,read⟩ := u.get_line printed
  have eq := exact_standard W u.names (S := u.get) (fun _ _ h => u.equation h)
    A depth printed read
  exact eq ▸ read

theorem standard_iff (u : Data p d W) (A : Fm) (depth : A.len ≤ d)
    (printed : m.stream.member p (m.R.word (word A))) :
    u.get (m.R.word (word A)) v ↔ v = m.R.word (word (Node.desc W A)) :=
  ⟨fun h => u.single h (u.get_standard A depth printed),
    fun e => e.symm ▸ u.get_standard A depth printed⟩

end SIT.Sharp.Recast.Build.Data

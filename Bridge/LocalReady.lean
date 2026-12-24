import Bridge.LocalPrint
import Bridge.CertProjectRead
import Bridge.BindProject

/-! # All per-key certificates, including the nine guarded cases -/
namespace SIT.Sharp.Recast.Replay
variable [View]
open Node CertTape
noncomputable section
variable {m : World} {p : m.R.Word} {d : Nat} {W : List Nat}
    (L : Library W) (P : Projection.Tool W) (u : Build.Data p d W)

def localRate := Local.projectRate P + (Bind.projectRate P + Local.rate L)

def localRows := thenPrint (Local.Projects P u) (thenPrint (Bind.Project P u) (Local.Rows L u))

theorem printPlain : Print u (Local.projectRate P) (Local.Projects P u) :=
  ⟨fun {B} _ => Local.Projects.exist P u B,fun {_ _ _} => Local.Projects.single,
   fun {_ _} => Local.Projects.bound,fun {_} hr {_} hb {_} => Local.Projects.defn P hr hb⟩

theorem printGuard : Print u (Bind.projectRate P) (Bind.Project P u) :=
  ⟨fun {_} => Bind.Project.exist P u,fun {_ _ _} => Bind.Project.single,
   fun {_ _} => Bind.Project.bound,fun {_} hr {_} hb {_} => Bind.Project.defn P hr hb⟩

theorem localPrint : Print u (localRate L P) (localRows L P u) :=
  (printPlain P u).seq ((printGuard P u).seq (facts L u))

theorem localDelivers (c : Axiom.Collection W) : Delivers u c (localRows L P u) :=
  deliver L u c (S := Local.Projects P u) (T := Bind.Project P u)
    (fun {_ _ _} => Local.Projects.run) (fun {_ _ _} => Bind.Project.run)

end
end SIT.Sharp.Recast.Replay

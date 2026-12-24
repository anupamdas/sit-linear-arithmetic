import SIT.FragCalcNameLayout

/-!
# Proofs for the wrapped names used by the description table

These specialize to the very labels which recognize proofs internally.
The column in the node layout already includes the quantifier prefix.
-/
namespace SIT.FragNode.Names
open Form Semantics FragBuss FragModal FragModal.Replay FragPositive
open FragName.Templates FragCheck.GuardBridge FragDef Words
noncomputable section

variable {D : Type} {R : Ops D} {i : Nat} {H : R.Models i} {hi : 1 ≤ i}
  {W : List Nat} {C E K : Nat} {v w x y a q : H.ring.Word}

abbrev hp (hi : 1 ≤ i) := FragPresentation.pos FragU.cleanLength.wf hi
abbrev bundle (H : R.Models i) (hi : 1 ≤ i) := model H FragU.cleanLength (length_meaning H hi)
abbrev grammar (H : R.Models i) (hi : 1 ≤ i) := tests H hi FragU.cleanLength (length_meaning H hi)

private def plain (D : Type) : Ctx D := ⟨Unit,0,fun _ _ => True,fun _ _ _ _ => trivial⟩
private theorem sat (R : Ops D) : (plain D).sat (fun _ => R.zero) () := trivial

theorem graph_cert (c : Certificates (hp hi) i hi W C)
    (h : graph W (words H hi) v x) {z : Bool} (hz : IsZero (m := bundle H hi) v z) :
    Proof (hp hi) (grammar H hi) (power H.ring v.scale C)
      (FragName.Templates.line (m := bundle H hi) (hp hi) z x) := by
  obtain ⟨r,⟨_,_,tr,b⟩,rfl⟩ := unwrapped h
  exact c (closed H hi FragU.cleanLength (length_meaning H hi))
    (labels_def H hi FragU.cleanLength (length_meaning H hi) (plain D)).sig (sat R) tr b hz

theorem graph_available (c : Certificates (hp hi) i hi W C)
    (h : graph W (words H hi) v x) {z : Bool} (hz : IsZero (m := bundle H hi) v z)
    (lv : R.le v.scale (FragModal.Replay.weight (bundle H hi) a)) (lk : C ≤ K) :
    Available (hp hi) (table H hi) K q a
      (FragName.Templates.line (m := bundle H hi) (hp hi) z x) :=
  (graph_cert c h hz).available lv lk

theorem graph_apart (s : Separation (hp hi) i hi W E)
    (h : graph W (words H hi) v x) (g : graph W (words H hi) w y) (ne : v ≠ w) :
    Proof (hp hi) (grammar H hi) (power H.ring (H.ring.mulFn v.scale w.scale) E)
      (apartLine (m := bundle H hi) (hp hi) x y) := by
  obtain ⟨_,⟨_,_,tr,b⟩,rfl⟩ := unwrapped h
  obtain ⟨_,⟨_,_,ts,d⟩,rfl⟩ := unwrapped g
  exact s (closed H hi FragU.cleanLength (length_meaning H hi))
    (labels_def H hi FragU.cleanLength (length_meaning H hi) (plain D)).sig (sat R) tr ts b d ne

theorem graph_apart_available (s : Separation (hp hi) i hi W E)
    (h : graph W (words H hi) v x) (g : graph W (words H hi) w y) (ne : v ≠ w)
    (lv : R.le v.scale (FragModal.Replay.weight (bundle H hi) a))
    (lw : R.le w.scale (FragModal.Replay.weight (bundle H hi) a)) (lk : E+E ≤ K) :
    Available (hp hi) (table H hi) K q a (apartLine (m := bundle H hi) (hp hi) x y) :=
  (graph_apart s h g ne).available_pair lv lw lk

theorem graph_test {j : Nat} (t : FragCheck.GuardBridge.Test hi FragU.cleanLength W j C)
    (h : graph W (words H hi) v x) :
    let m := bundle H hi
    let proves := Proof (hp hi) (grammar H hi) (power H.ring v.scale C)
    (v = H.ring.word (varWord j) → proves (nameLiteral (m := m) (hp hi) j x)) ∧
    (v ≠ H.ring.word (varWord j) → proves (deny (m := m) (hp hi) j x)) := by
  obtain ⟨r,tr,rfl⟩ := unwrapped h
  exact t H (length_meaning H hi) tr

end
end SIT.FragNode.Names

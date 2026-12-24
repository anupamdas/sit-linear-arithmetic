import SIT.FragAxiomSound
import SIT.FragNodeEquationProof
import SIT.FragCalcNameType
import SIT.FragCheckBinaryStable
import SIT.FragModalMatches

/-!
# Discharging the leaf and side premises of an axiom frame

Name certificates and disjointness have costs charged to the printed
unary names. The literal premises use a fixed proof for each standard
index. The formula and matrix certificates are read from the earlier
part of the proof without any new proof search.
-/
namespace SIT.FragAxiom
open Form Semantics FragPositive FragNode FragNode.Names Words
open FragName.Templates (wrap apartLine nameLiteral Separation)
open FragModal.Model (print)
open FragModal.Replay (Available)
open FragNodeEquation (print_pass)
noncomputable section

variable {i : Nat} {D : Type} {R : FragBuss.Ops D}
    {H : R.Models i} {hi : 1 ≤ i} {W : List Nat} {C E K : Nat}
    {f : Term → H.ring.Word} {q a v w : H.ring.Word}

local notation "μ" => words H hi
local notation "M" => bundle H hi
local notation "π" => hp hi

namespace Term

theorem print_leaf (H : R.Models i) (hi : 1 ≤ i) (W : List Nat)
    (f : Term → H.ring.Word) (A : Fm) (t : Term) :
    print (m := bundle H hi) (hp hi) f ((NodeCert.cert A (hole t)).subst (pass W 0)) =
      line (m := bundle H hi) (hp hi) A (wrap (m := bundle H hi) (hp hi) W (f t)) := by
  rw [Binary.leaf_sub]
  have e : pass W 0 t = (fol Term).atVar 0 (pass W 0 t 0) := rfl
  rw [e, line_print, print_pass (hp hi)]
  rfl

theorem typed (c : Typed hi W C) {j : Nat}
    (h : Names.graph W (μ) v (wrap (m := M) π W (f (.name j))))
    (le : R.le v.scale (FragModal.Replay.weight (M) a)) (k : C ≤ K) :
    Available (m := M) π (table H hi) K q a (print (m := M) π f
      ((NodeCert.cert isName.body (hole (name j))).subst (pass W 0))) := by
  rw [print_leaf]
  exact c.available (b := false) h (by simp) le k

theorem literal_rate (hi : 1 ≤ i) (hw : 0 ∉ W) (j : Nat) :
    ∃ C, ∀ {D : Type} {R : FragBuss.Ops D} {H : R.Models i} {f : Term → H.ring.Word}
      {q a : H.ring.Word} {K : Nat},
      Names.graph W (words H hi) (H.ring.word (varWord j))
        (wrap (m := bundle H hi) (hp hi) W (f (.lit j))) →
      R.le (H.ring.word (varWord j)).scale (FragModal.Replay.weight (bundle H hi) a) → C ≤ K →
      Available (m := bundle H hi) (hp hi) (table H hi) K q a
        (print (m := bundle H hi) (hp hi) f ((literal j).subst (pass W 0))) := by
  obtain ⟨C,h⟩ := FragName.Templates.literal (hp hi) hw j
  refine ⟨C,?_⟩
  intro D R H f q a K hg le k
  have closed := FragCheck.GuardBridge.closed H hi FragU.cleanLength (length_meaning H hi)
  obtain ⟨y,⟨_,_,tr,hy⟩,e⟩ := Names.unwrapped hg
  have av := (h closed tr hy).available (q := q) le k
  rw [← e] at av
  rw [literal,subst,subst,subst,subst_embed,print,print,print_pass (hp hi)]
  simpa only [nameLiteral,print,FragModal.Model.print_embed,wrap] using av

theorem earlier {t : H.ring.Word} {r : Pass.Request} {j : Term}
    (ct : Pass.certified (m := μ) i t q)
    (hit : (μ).stream.lookup t v (wrap (m := M) π W (f j)))
    (mem : r ∈ Pass.requests i) (need : Pass.needed (m := μ) i v r) :
    Available (m := M) π (table H hi) K q a (print (m := M) π f
      ((NodeCert.cert (Pass.test i r) (hole j)).subst (pass W 0))) := by
  obtain ⟨u,hu⟩ := hit
  have prev := ct u _ _ hu r mem need
  rw [Binary.cert_transfer H hi] at prev
  rw [print_leaf]
  exact Available.earlier prev _ _

end Term

namespace Scheme

theorem guard_pair (c : Typed hi W C) (s : Separation π i hi W E) {r : Nat × Nat}
    (hx : Names.graph W (μ) v (wrap (m := M) π W (f (.name r.1))))
    (hy : Names.graph W (μ) w (wrap (m := M) π W (f (.name r.2))))
    (ne : v ≠ w) (lx : R.le v.scale (FragModal.Replay.weight (M) a)) (ly : R.le w.scale (FragModal.Replay.weight (M) a))
    (ck : C ≤ K) (ek : E+E ≤ K) :
    ∀ B ∈ guard r, Available (m := M) π (table H hi) K q a
      (print (m := M) π f (B.subst (pass W 0))) := by
  intro B hb
  simp only [guard,List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with rfl|rfl|rfl
  · exact Term.typed c hx lx ck
  · exact Term.typed c hy ly ck
  · simp only [subst,print,print_pass (hp hi)]
    exact graph_apart_available s hx hy ne lx ly ek

end Scheme
end
end SIT.FragAxiom

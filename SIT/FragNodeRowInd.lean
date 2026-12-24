import SIT.FragNodeStore
import SIT.FragNodeRead

/-!
# Formation induction on a fixed table

A row may use only values from the strict prefix stored with that row.
Induct on an upper bound on the scale of these prefixes. The assertion
is a single sharp scan of a fixed word, with a two-sided form test on
the value of each visible row.
-/
namespace SIT.FragNode
open FragDef FragScan
open FragTable (Model)
open FragScan.Grammar (tallies)
variable {m : Model} {t r a b : m.R.Word}

theorem row_lt (h : m.stream.row t r a b) : m.R.LT r.scale t.scale := by
  obtain ⟨_,_,_,_,_,v,e⟩ := h
  rw [e]
  have push (u x : m.R.Word) : m.R.LT u.scale (m.stream.push u x).scale :=
    m.R.lt_of_le_of_lt (FragWord.Word.left_le_cat_scale m.ind u x)
      (FragWord.Word.left_lt_cat_scale m.ind _ _ m.stream.nonempty)
  exact m.R.lt_of_lt_of_le
    (m.R.lt_trans (push r m.stream.empty) (m.R.lt_trans (push _ a) (push _ b)))
    (FragWord.Word.left_le_cat_scale m.ind _ v)

def Formed (m : Model) (t : m.R.Word) :=
  ∀ {a b}, m.stream.lookup t a b → tallies.form m b

private def Visible (m : Model) (t : m.R.Word) (j : m.D) :=
  ∀ r a b, m.stream.row t r a b → m.M.le j r.scale ∨ tallies.form m b

private theorem visible_def {Γ : Ctx m.D} {t : WFn m.h Γ} {j : Fn Γ}
    (ht : WNum m.h Γ t) (hj : Num m.O Γ j) : Sig m.O Γ (fun x => Visible m (t x) (j x)) := by
  apply ht.allRow (Nat.le_refl 1) (G := fun x r _ b => m.M.le (j x) r.scale ∨ tallies.form m b)
  intro Δ s e r a b hr _ hb
  exact ((hj.lift e).le hr.scale).yes.or (tallies.form_def hb).yes

theorem formed_induction
    (step : ∀ r a b, m.stream.row t r a b → Formed m r → tallies.form m b) :
    Formed m t := by
  let g : Ctx m.D := ⟨Unit,0,fun _ _ => True,fun _ _ _ _ => trivial⟩
  have z : g.sat (fun _ => m.O.zero) () := trivial
  apply Ctx.withWord (H := m.h) z t
  intro Δ s e τ x hx ht
  have start : Visible m t m.O.zero := by
    rw [← m.h.emb_zero]
    exact fun _ _ _ _ => Or.inl (m.R.least _)
  have next : ∀ j, Visible m t j → Visible m t (m.O.succ j) := by
    intro j ih r a b hr
    apply Classical.or_iff_not_imp_left.mpr
    intro lt
    have le : m.M.le r.scale j := by
      apply (m.R.lt_succ_iff _ _).mp
      change ¬ m.M.le (m.h.ring.addFn j (m.h.ring.emb 1)) r.scale
      rw [m.h.add_eq,m.h.emb_one]
      exact lt
    apply step _ _ _ hr
    rintro u v ⟨q,hq⟩
    have eq := Layout.row_pref hr
    obtain ⟨w,ew⟩ := eq
    have row : m.stream.row t q u v := by
      rw [ew]
      exact m.stream.row_left hq
    exact (ih q u v row).resolve_left (m.R.lt_of_lt_of_le (row_lt hq) le)
  have all := FragDef.induct m.h (Nat.le_refl _) (F := fun _ j => Visible m t j) hx
    (visible_def (ht.lift Δ.ext) (Num.last m.O Δ)) start next
  rintro a b ⟨r,hr⟩
  exact (all t.scale r a b hr).resolve_left (row_lt hr)

end SIT.FragNode

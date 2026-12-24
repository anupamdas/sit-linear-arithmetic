import SIT.SharpTemplates
import SIT.Patterns

/-!
# Applying a fixed template using previously available lines

An ordinary proof prefix supplies the antecedents. Append the fixed
template once, then one literal modus ponens line per antecedent. The
bound applies to the extension of the existing proof. The last line is
the requested conclusion, even for the empty list of antecedents.
-/
namespace SIT.Sharp.Syntax
open FragModal
open Patterns (chain)
noncomputable section
variable {m : World} {P : Type} {ps : List (Form P)} {A : Form P} {f : P → m.R.Word}
    {q p y : m.R.Word} {u : m.D} {k : Nat}

def Good (q : m.R.Word) := m.stream.good (m.stream.ok (labels m)) q

def Ends (m : World) (q y : m.R.Word) (u : m.D) (k : Nat) :=
  ∃ p, Pref q p ∧ m.stream.accept (labels m) p y ∧
    m.M.le p.scale (m.R.mulFn q.scale (FragModal.power m.R u k))

theorem Ends.start (hq : Good q) (hp : m.stream.accept (labels m) p y)
    (cost : m.M.le p.scale (FragModal.power m.R u k)) : Ends m q y u k := by
  let S := m.stream
  have ok := S.good_cat (S.ok_mono (labels m)) hq hp.1
  obtain ⟨_,hc,r,br,eq⟩ := hp
  refine ⟨S.cat q p,⟨p,rfl⟩,⟨ok,hc,S.cat q r,S.break_cat hq.1 br,?_⟩,
    m.R.mul_le_mul_left _ cost⟩
  rw [eq]
  repeat rw [S.assoc]

theorem Ends.mp {x : m.R.Word} {j : Nat}
    (h : Ends m q (m.R.word [.imp] ⋄ x ⋄ y) u k)
    (hx : m.stream.member q x) (hy : (exam m).form y) (hc : m.stream.clean y)
    (cost : m.M.le (m.R.mulFn y.scale (m.R.emb 16)) (FragModal.power m.R u j)) :
    Ends m q y u (k+j) := by
  let S := m.stream
  obtain ⟨p,⟨d,rfl⟩,hp,b⟩ := h
  have v := S.accept_snoc (labels m) hp.1 hc
    ⟨hy,Or.inr (Or.inl ⟨x,S.member_left hx,S.accept_member (labels m) hp⟩)⟩
  refine ⟨_,⟨S.cat (S.cat d y) S.sep,?_⟩,v,?_⟩
  · change S.cat (S.cat (S.cat q d) y) S.sep = S.cat q _
    repeat rw [S.assoc]
  · change m.M.le (m.R.mulFn (m.R.mulFn (q ⋄ d).scale y.scale) (m.R.emb 16)) _
    rw [m.R.mul_assoc,FragModal.power_add,← m.R.mul_assoc q.scale]
    exact m.R.mul_le_mul b cost

private def charge (A : Form P) : List (Form P) → Nat
  | [] => 0
  | _ :: ps => ((chain ps A).len + 1) + charge A ps

private theorem discharge (h : Ends m q (printed f (chain ps A)) u k)
    (hu : m.M.le (m.R.emb 16) u) (hf : ∀ i, (exam m).form (f i))
    (hc : ∀ i, m.stream.clean (f i)) (hs : ∀ i, m.M.le (f i).scale u)
    (facts : ∀ B ∈ ps, m.stream.member q (printed f B)) :
    Ends m q (printed f A) u (k + charge A ps) := by
  induction ps generalizing k with
  | nil => exact h
  | cons B ps ih =>
    let Y := printed f (chain ps A)
    have form : (exam m).form Y := (closed m).print_form hf _
    have clean : m.stream.clean Y := FragModal.Model.print_clean
      (m := m.target) (hp := hasWords) (f := f) hc _
    have cost : m.M.le (m.R.mulFn Y.scale (m.R.emb 16))
        (FragModal.power m.R u ((chain ps A).len+1)) := by
      rw [FragModal.power]
      exact m.R.mul_le_mul (FragModal.Model.print_bound hasWords
        (m := m.target) (f := f) hu hs _) hu
    change Ends m q (m.R.word [.imp] ⋄ printed f B ⋄ Y) u k at h
    rw [charge,← Nat.add_assoc]
    exact ih (h.mp (facts B (by simp)) form clean cost)
      (fun b hb => facts b (List.mem_cons_of_mem _ hb))

def Emits (ps : List (Form P)) (A : Form P) :=
  ∃ k : Nat, ∀ (m : World) (q : m.R.Word) (u : m.D) (f : P → m.R.Word),
    Good q → m.M.le (m.R.emb 16) u →
    (∀ i, (exam m).form (f i)) → (∀ i, m.stream.clean (f i)) →
    (∀ i, m.M.le (f i).scale u) →
    (∀ B ∈ ps, m.stream.member q (printed f B)) → Ends m q (printed f A) u k

theorem emit (h : Fits (chain ps A)) : Emits ps A := by
  obtain ⟨k,h⟩ := h
  refine ⟨k + charge A ps,?_⟩
  intro m q u f hq hu hf hc hs facts
  obtain ⟨p,hp,pr⟩ := h m u f hu hf hc hs
  exact discharge (Ends.start hq pr hp) hu hf hc hs facts

theorem emit_template (h : FragCalc.Provable T0.allowed T0.axioms (chain ps A)) (v : Nat) :
    ∃ names : List Nat, ∀ W : List Nat, (∀ x ∈ names, x ≠ v → x ∈ W) →
      Emits (ps.map (·.subst (SIT.pass W v))) (A.subst (SIT.pass W v)) := by
  obtain ⟨names,g⟩ := template h v
  refine ⟨names,?_⟩
  intro W hw
  have he : (chain ps A).subst (SIT.pass W v) =
      chain (ps.map (·.subst (SIT.pass W v))) (A.subst (SIT.pass W v)) := by
    clear h g
    induction ps with
    | nil => rfl
    | cons _ _ ih => exact congrArg (Form.imp _) ih
  exact emit (he ▸ g W hw)

end
end SIT.Sharp.Syntax

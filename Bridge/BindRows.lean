import Bridge.BindLocal
import Bridge.BindReader

/-!
# The guarded universal certificate at a sorted row

The implication tail supplies its formation proof. Its immediate child,
the matrix underneath the guard, supplies its own matrix proof. Both
are strictly shorter than the quantified row. Active input names and
their separations are the remaining local premises.
-/
namespace SIT.Sharp.Recast.Node.Bind
variable [View]
open Grammar Words FragLengthGraph Build FragDef
noncomputable section
variable {m : World} {p a B q w : m.R.Word} {d : Nat} {W : List Nat}
    {u : Data p d W} {ρ : Nat → m.R.Word} {t : Tree} {f : P → m.R.Word} {L : Library W}

theorem Values.supply (v : Values u t ρ a f) (h : Matches B t ρ a) (ht : t ∈ patterns)
    (mark : Mark.marked lengthF p d B) (first : First B t ρ a)
    (facts : ∀ A, Mark.retained lengthF p d A → m.R.LT (m.h.size A) (m.h.size B) →
      CertTape.Facts u A q) (names : ReadyNames u B q) :
    requires W t m f q ∧ u.term B = atNode W f raw := by
  have n := names _ _ _ first
  have act : u.name (ρ 0) (atKey W f binderKey) :=
    v.arg (i:=binderKey) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
  have ta : u.get (tail t ρ a) (atKey W f tailKey) :=
    v.arg (i:=tailKey) (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  have av : u.get a (atKey W f body) := v.arg (i:=body) (List.mem_cons_self ..)
  have b := h.binder ht
  have hg := b.2.2.1
  have ha := b.2.2.2.2
  have hf : tallies.form m (tail t ρ a) := tallies.form_imp hg ha
  have vis := h.marked ht mark
  have edge : Mark.child false B (tail t ρ a) := by
    rw [b.1]
    exact Mark.all_child b.2.1 hf
  have earlier : m.R.LT (m.h.size (tail t ρ a)) (m.h.size B) :=
    fun bad => Mark.child_shorter edge ((size_le ..).mp bad)
  have lower : m.R.LT (m.h.size a) (m.h.size B) :=
    m.R.lt_of_lt_of_le (fun bad =>
      Mark.child_shorter (Mark.imp_child hg ha true) ((size_le ..).mp bad)) (m.R.le_of_lt earlier)
  have fi := (facts _ (Or.inl vis.1) earlier).1
  have ma := (facts _ vis.2 lower).2 h.2.2.1
  rw [u.term_eq ta] at fi
  rw [u.term_eq av] at ma
  refine ⟨⟨n.1 0 (List.mem_cons_self ..) _ act,fi,ma,?_,?_,fun _ =>
    v.localFacts h ht mark first names⟩,?_⟩
  · have read := v.part h ht mark t.root
    rw [(check ht).2] at read
    exact (u.term_eq ta).symm.trans (from_binary (s:=.imp) (l:=true) (n:=true)
      (i:=key t) (k:=body) (by decide) rfl vis.1 read ⟨ha,av⟩)
  · intro j hj ne
    exact n.2 j hj ne _ _ (v.child (Tree.used_iff.mp hj)) act
  · rw [b.1] at mark ⊢
    exact from_binary (u:=u) (f:=f) (s:=.all) (l:=false) (n:=true)
      (i:=binderKey) (k:=tailKey) (by decide) rfl mark ⟨b.2.1,act⟩ ⟨hf,ta⟩

theorem Rows.run (h : Rows L u B w) (hq : ValidPrefix q)
    (facts : ∀ A, Mark.retained lengthF p d A → m.R.LT (m.h.size A) (m.h.size B) →
      CertTape.Facts u A q) (names : ReadyNames u B q) :
    m.stream.accept (Recast.labels m) (q ⋄ w) (Field.matrix.line (u.term B)) := by
  obtain ⟨mark,t,ρ,a,first,f,v,rfl⟩ := h
  have matchB := First.matches first
  have ht := First.mem first
  obtain ⟨req,eq⟩ := v.supply matchB ht mark first facts names
  rw [eq]
  exact L.guard_ok _ ht m q f hq (fun i => (v.sound matchB ht mark i).1) req

end
end SIT.Sharp.Recast.Node.Bind

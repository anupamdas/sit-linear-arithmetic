import Bridge.ReplayBind

/-!
# Correctness and cost of the two chronological rows

All inputs are read from the same completed table. On the left, a
selected axiom block, one generalization block or one literal MP line
is printed. On the right, at most one implication is cached.
-/
namespace SIT.Sharp.Recast.Padded
open Sharp.Padded
variable [View]
open FragDef Semantics Grammar Chronological
open Names (wrappedWord certificate truth)
noncomputable section
variable {m : World} {p b r a v w x y : m.R.Word} {W : List Nat} {d k : Nat}
    {R : Rows m} {Γ : Ctx m.D}
    (u : Build.Data p d W) (g : Binary.Programs W)

def binaryRate (W : List Nat) (ds : List Binary.F) :=
  FragModal.Model.cost ds * (Build.rate W + 1)

def lineRate (g : Binary.Programs W) (k : Nat) :=
  k + mpCost W + binaryRate W g.major + binaryRate W (g.general false) + binaryRate W (g.general true)

theorem major_fits (hp : ValidPrefix p) (k : Nat) :
    Fits p (lineRate g k) (major u g) := by
  apply fits_mono (k := binaryRate W g.major) (by unfold lineRate; omega)
  intro r a seg w h
  rcases h with ⟨x,y,pair,rfl⟩|⟨_,rfl⟩
  · apply charge u ⟨r,seg⟩
    rw [pair_term u hp ⟨r,seg⟩ pair]
    exact block_size _ (args_fit W) _
  rw [size_empty,m.h.emb_zero]
  exact m.h.discrete.least _

theorem first_fits (hp : ValidPrefix p) (ax : Fits p k R) :
    Fits p (lineRate g k) (first u g R) := by
  intro r a seg w h
  rcases h with ⟨_,entry⟩|⟨x,y,gen,v,hv,rfl⟩|⟨_,rfl⟩
  · exact fits_mono (by unfold lineRate; omega) ax seg entry
  · let z := truth (x = m.R.word [.v])
    have le : binaryRate W (g.general z) ≤ lineRate g k := by
      unfold lineRate
      cases z <;> omega
    apply m.h.discrete.trans _ (m.h.discrete.mul_mono _ ((m.R.le ..).mpr le))
    apply charge u ⟨r,seg⟩
    rw [gen_term u hp seg gen hv]
    exact block_size _ (args_fit W) _
  · have le : mpCost W ≤ lineRate g k := by unfold lineRate; omega
    exact m.h.discrete.trans (mp_size u ⟨_,seg⟩) (m.h.discrete.mul_mono _ ((m.R.le ..).mpr le))

theorem gives_major (hp : ValidPrefix p) (pre : Certificates b u)
    (s : m.stream.segment p r a) (h : Pair p a x y) :
    Delivers b (· = u.lifted a) (arrow (u.lifted x) (u.lifted y)) (g.cache (u.raw x) (u.raw y)) := by
  intro q front valid prem
  have ha : m.stream.member p a := ⟨r,s⟩
  have X := Mark.line_retained FragLengthGraph.lengthF d h.1
  have Y := Mark.line_retained FragLengthGraph.lengthF d h.2.1
  have left := member_extend front (pre.form _ h.1)
  have right := member_extend front (pre.form _ h.2.1)
  have main := prem _ rfl
  change m.stream.member q (Binary.lifted (u.term a)) at main
  change m.stream.accept _ _ (arrow (Binary.lifted (u.term x)) (Binary.lifted (u.term y)))
  rw [pair_term u hp ha h] at main
  rw [u.term_wrap X] at left ⊢
  rw [u.term_wrap Y] at right ⊢
  exact g.cache_accept valid (u.raw_valid X).1 (u.raw_valid Y).1 main left right

theorem gives_gen (hp : ValidPrefix p) (pre : Certificates b u)
    (s : m.stream.segment p r a) (h : Gen r a x y) :
    ∃ w, general u g x y w ∧ Delivers b (· = u.lifted y) (u.lifted a) w := by
  obtain ⟨v,hv,form⟩ := name_raw u s h
  refine ⟨_,⟨v,hv,rfl⟩,?_⟩
  intro q front valid prem
  have ha : m.stream.member p a := ⟨r,s⟩
  rw [h.2.2.2] at ha
  have old := member_extend front (pre.name x y ha h.2.1 _ hv)
  have Y := Mark.line_retained FragLengthGraph.lengthF d (gen_member s h)
  have main := prem _ rfl
  change m.stream.member q (Binary.lifted (u.term y)) at main
  rw [u.term_wrap Y] at main
  change m.stream.accept _ _ (Binary.lifted (u.term a))
  rw [gen_term u hp s h hv]
  exact g.gen_accept valid form (u.raw_valid Y).1 old main

omit [View] in
private theorem printed_form {P : Type} (f : P → m.R.Word)
    (hf : ∀ i, tallies.form m (f i)) (A : Form P) :
    tallies.form m (Syntax.printed f A) :=
  @FragCheck.Pattern.Closed.print_form T0 m.target P f hasWords (Syntax.exam m) (Syntax.closed m) hf A

theorem lifted_form (ha : m.stream.member p a) : tallies.form m (u.lifted a) := by
  unfold Build.Data.lifted
  exact printed_form (fun _ : Unit => u.term a)
    (fun _ => (u.valid (u.line_get ha)).1) (FragModal.Replay.liftPattern Ordinary.checker)

theorem assemble (hp : ValidPrefix p) (pre : Certificates b u) (ax : AxKit b u k R) (j : Nat) :
    Partition p b u.lifted (j+j) (tape p j (first u g R) (major u g)) (middle j) := by
  refine ⟨fun _ h => lifted_form u h,?_,?_,?_⟩
  · intro r a seg ok
    rcases Chronological.choose r a with e|⟨x,y,h⟩|h
    · obtain ⟨w,entry,emit⟩ := ax.proof seg e
      exact .ax e w ⟨r,a,seg,.inl ⟨rfl,rfl,.inl ⟨e,entry⟩⟩⟩ emit
    · obtain ⟨w,entry,emit⟩ := gives_gen u g hp pre seg h
      exact .gen x y h.2.1 h.2.2.1 h.2.2.2 w
        ⟨r,a,seg,.inl ⟨rfl,rfl,.inr (.inl ⟨x,y,h,entry⟩)⟩⟩ emit
    · obtain ⟨y,hy,hi⟩ := h.premises ok
      exact .mp y hy hi ⟨r,a,seg,.inl ⟨rfl,rfl,.inr (.inr ⟨h,rfl⟩)⟩⟩
  · intro r a seg x y hx hy e
    have pair : Pair p a x y := ⟨hx,hy,e⟩
    exact ⟨_,⟨r,a,seg,.inr ⟨rfl,rfl,.inl ⟨x,y,pair,rfl⟩⟩⟩,gives_major u g hp pre seg pair⟩
  · intro r a seg no
    exact ⟨r,a,seg,.inr ⟨rfl,rfl,.inr ⟨no,rfl⟩⟩⟩

end
end SIT.Sharp.Recast.Padded

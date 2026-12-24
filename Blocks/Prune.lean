import Blocks.Blocks

/-!
# Preserving the short lines in a mixed derivation

We only spend constructor records for long roots. A short child of a
long root is kept literally. This works even when the same major premise
is used many times and when a protected child occurs inside a matrix.
-/

namespace Blocks.Search
open SIT SIT.Form SIT.Replay SIT.Marking SIT.FragCalc.Pruning
open SIT.FragPresentation.Guards SIT.FragLengthGraph

def pim (a : Fm) : Form Fm :=
  let v := hole a 0
  let h := all 4 (imp (atom (.add 0 0 4)) (imp (neg (Form.eq 4 1)) (atom (.succ 4 1))))
  imp (conj (all 0 (imp (.atom (.zero 0)) v))
    (all 1 (imp (all 0 (imp h v)) (all 0 (imp (Form.eq 0 1) v)))))
      (all 0 v)

def layers := depth base (pind fallback)

variable {a b g : Fm} {p l m P : List Fm} {t i d : Nat}

theorem pim_height (a : Fm) : height (pim a) ≤ height (pind fallback) := by
  simp only [pim,conj,height,pind,halfTest,FragPresentation.Instr.guard,fallback,Form.eq]
  exact Nat.le_refl _

theorem pind_eq (cov : CoversMarks layers l m) (h : pind a ∈ l) :
    prune m (pind a) = pind (prune m a) := by
  have hh : (pim a).subst (fun x _ => x) ∈ marks 0 l := h
  have hle : 0 + height (pim a) ≤ layers := by
    unfold layers depth
    have := pim_height a
    omega
  exact cov.pattern (pim a) (fun x _ => x) hh hle

theorem prune_S (cov : CoversMarks layers l (guarded lengthF m)) (h : a ∈ l)
    (hx : S.ax a) : S.ax (prune (guarded lengthF m) a) := by
  rcases hx with h0|⟨f,hf,hw,h1,rfl⟩
  · exact .inl (cov.ax (fun _ hs => by contradiction) h h0)
  · rw [pind_eq cov h]
    exact .inr ⟨_,prune_admits lengthF m 0 _ hf,prune_wf _ hw,
      prune_absent _ (by decide) h1,rfl⟩

def long (t : Nat) (p : List Fm) := p.filter (fun a => decide (t < a.len))
def literals (t : Nat) (p : List Fm) :=
  ((long t p).flatMap children).filter (fun a => decide (a.len ≤ t))
def inside (l : List Fm) := l.flatMap fun a => marks (height a) [a]
def sites (t : Nat) (p : List Fm) := marks layers (long t p) ++ inside (literals t p)
def mask (t : Nat) (p : List Fm) := guarded lengthF (sites t p)
def trim (t : Nat) (p : List Fm) (a : Fm) :=
  if a.len ≤ t then a else prune (mask t p) a

theorem mem_long : a ∈ long t p ↔ a ∈ p ∧ t < a.len := by simp [long]
theorem mem_lit : a ∈ literals t p ↔
    (∃ b ∈ long t p, a ∈ children b) ∧ a.len ≤ t := by simp [literals]

theorem covered (t : Nat) (p : List Fm) : CoversMarks layers (long t p) (mask t p) :=
  fun _ ha => old _ (List.mem_append_left _ ha)

theorem member (ha : a ∈ long t p) : a ∈ mask t p :=
  covered t p a (root _ ha)

theorem lit_cover (ha : a ∈ literals t p) : CoversMarks (height a) [a] (mask t p) :=
  fun _ h => old _ (List.mem_append_right _
    (List.mem_flatMap.mpr ⟨a,ha,h⟩))

theorem lit_fixed (ha : a ∈ inside (literals t p)) : prune (mask t p) a = a := by
  obtain ⟨b,hb,h⟩ := List.mem_flatMap.mp ha
  exact full_guard (lit_cover hb) h

theorem child_fixed (ha : a ∈ long t p) (hb : b ∈ children a) :
    prune (mask t p) b = trim t p b := by
  unfold trim
  split
  · rename_i he
    exact (lit_cover (mem_lit.mpr ⟨⟨a,ha,hb⟩,he⟩)).fixed
      (List.mem_singleton_self _) (Nat.le_refl _)
  · rfl

theorem trim_ax (h : a ∈ p) (hx : S.ax a) : S.ax (trim t p a) := by
  unfold trim
  split
  · exact hx
  · rename_i he
    exact prune_S (m := sites t p) (covered t p) (mem_long.mpr ⟨h,Nat.lt_of_not_ge he⟩) hx

theorem trim_imp (h : imp a b ∈ p ∨ (imp a b).len ≤ t) :
    trim t p (S.imp a b) = S.imp (trim t p a) (trim t p b) := by
  change trim t p (imp a b) = imp (trim t p a) (trim t p b)
  by_cases e : (imp a b).len ≤ t
  · have e1 := Nat.le_trans (Nat.le_of_lt (shorter (a := imp a b)
      (c := a) (by simp [children]))) e
    have e2 := Nat.le_trans (Nat.le_of_lt (shorter (a := imp a b)
      (c := b) (by simp [children]))) e
    simp only [trim,if_pos e,if_pos e1,if_pos e2]
  · have g := mem_long.mpr ⟨h.resolve_right e,Nat.lt_of_not_ge e⟩
    rw [trim,if_neg e,prune,if_pos (member g),child_fixed g (b := a) (by simp [children]),
      child_fixed g (b := b) (by simp [children])]

theorem trim_all (h : all i a ∈ p) :
    trim t p (S.all i a) = S.all i (trim t p a) := by
  change trim t p (all i a) = all i (trim t p a)
  by_cases e : (all i a).len ≤ t
  · have e1 := Nat.le_trans (Nat.le_of_lt (shorter (a := all i a)
      (c := a) (by simp [children]))) e
    simp only [trim,if_pos e,if_pos e1]
  · have g := mem_long.mpr ⟨h,Nat.lt_of_not_ge e⟩
    rw [trim,if_neg e,prune,if_pos (member g),child_fixed g (b := a) (by simp [children])]

def Short (t : Nat) (l : List Fm) := ∀ z ∈ l, z.len ≤ t

theorem short_map (p : List Fm) (h : Short t l) : l.map (trim t p) = l := by
  exact List.map_congr_left (g := id) (fun a ha => if_pos (h a ha)) |>.trans (List.map_id _)

theorem trim_derivation (hp : Short t P) (incl : ∀ z ∈ l, z ∈ p)
    (h : Derivation S P l) : Derivation S P (l.map (trim t p)) := by
  induction h with
  | nil => exact .nil
  | @snoc r a _ step ih =>
    have ir : ∀ z ∈ r, z ∈ p := fun z hz => incl _ (List.mem_append_left _ hz)
    have ha := incl a (by simp)
    have prev : ∀ z ∈ P ++ r, trim t p z ∈ P ++ r.map (trim t p) := by
      intro z hz
      rw [← short_map p hp,← List.map_append]
      exact List.mem_map_of_mem hz
    rw [List.map_append,List.map_singleton]
    apply (ih ir).snoc
    cases step with
    | ax hx => exact .ax (trim_ax ha hx)
    | @mp z _ h1 h2 =>
      have key : imp z a ∈ p ∨ (imp z a).len ≤ t :=
        (List.mem_append.mp h2).elim (fun e => .inr (hp _ e)) (fun e => .inl (ir _ e))
      have impLine := prev _ h2
      rw [trim_imp key] at impLine
      exact .mp (prev _ h1) impLine
    | gen x hx =>
      rw [trim_all (i := x) ha]
      exact .gen x (prev _ hx)

theorem trim_final (hp : Short t P) (ha : a.len ≤ t)
    (d : Derivation S P (l ++ [a])) :
    Derivation S P (l.map (trim t (l ++ [a])) ++ [a]) := by
  have h := trim_derivation hp (p := l ++ [a]) (fun _ h => h) d
  rw [List.map_append,List.map_singleton,show trim t (l ++ [a]) a = a from if_pos ha] at h
  exact h

end Blocks.Search


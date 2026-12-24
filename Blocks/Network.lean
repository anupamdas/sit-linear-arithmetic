import Blocks.Graph

/-!
# Composition and length control for the lemma graph

Every implication available to an outer rule is either a lemma output
or was obtained by peeling a previous implication. A longer generalization
could feed only another longer generalization, contradicting rootedness.
-/

namespace Blocks.Graph
open SIT SIT.Form SIT.Replay

variable {C : Calculus Fm Nat} {P p q : List Fm} {a b f : Fm} {n : Nat}
  {v w z : Vertex} {vs ws ss tt : List Vertex}

structure Proof (C : Calculus Fm Nat) (vs : List Vertex) : Prop where
  ordered : Ordered C vs
  rooted : Rooted vs

theorem Proof.sole (d : Derivation C [] (p ++ [a])) : Proof C [unit p a] :=
  ⟨Ordered.snoc (vs := []) (v := unit p a) .nil d,Rooted.one _⟩

theorem Proof.mp (h : Proof C (vs ++ [v])) (g : Proof C (ws ++ [w]))
    (e : v.claim = imp w.claim b) :
    Proof C (((vs ++ [v]) ++ (ws ++ [w])) ++ [single b]) := by
  refine ⟨(h.ordered.concat g.ordered).snoc ?_,h.rooted.mp g.rooted e⟩
  change _ = [] ∧ Join _ b
  simp only [result_cat,result_one]
  exact ⟨rfl,.mp (a := w.claim) (by simp [e]) (by simp)⟩

theorem Proof.gen (h : Proof C (vs ++ [v])) (i : Nat) :
    Proof C ((vs ++ [v]) ++ [single (all i v.claim)]) := by
  refine ⟨h.ordered.snoc ?_,h.rooted.gen i⟩
  change _ = [] ∧ Join _ (all i v.claim)
  exact ⟨rfl,.gen i (by simp only [result_cat,result_one]; simp)⟩

def Verifies (C : Calculus Fm Nat) (p : List Fm) (a : Fm) :=
  ∃ vs v, Proof C (vs ++ [v]) ∧ v.claim = a ∧ lines (vs ++ [v]) = p

theorem Verifies.mp (h : Verifies C p (imp a b)) (g : Verifies C q a) :
    Verifies C (p ++ q ++ [b]) b := by
  obtain ⟨vs,v,h,e,rfl⟩ := h
  obtain ⟨ws,w,g,rfl,rfl⟩ := g
  exact ⟨_,_,h.mp g e,rfl,by simp only [lines_cat,lines_one]; rfl⟩

theorem Verifies.gen (h : Verifies C p a) (i : Nat) :
    Verifies C (p ++ [all i a]) (all i a) := by
  obtain ⟨vs,v,h,rfl,rfl⟩ := h
  exact ⟨_,_,h.gen i,rfl,by rw [lines_cat,lines_one]; rfl⟩

theorem verifies_iff (hc : Formats C) : Verifies C p a ↔ Checks C p a := by
  constructor
  · rintro ⟨vs,v,h,rfl,rfl⟩
    have hg := h.ordered.good hc
    rw [chunks_cat,chunks_one] at hg
    exact ⟨_,_,hg,rfl,by rw [lines,chunks_cat,chunks_one]⟩
  · intro h
    obtain ⟨l,rfl,g⟩ := checks_iff.mp h
    exact ⟨[],unit l a,Proof.sole g,rfl,by rw [List.nil_append,lines_one]; rfl⟩

def LeafBound (vs : List Vertex) (n : Nat) :=
  ∀ v ∈ vs, v.link = false → v.claim.len ≤ n

def MajorBound (vs : List Vertex) (n : Nat) :=
  ∀ a b, imp a b ∈ results vs → (imp a b).len ≤ n

theorem Ordered.majors (h : Ordered C vs) (hl : LeafBound vs n) :
    MajorBound vs n := by
  induction h with
  | nil => intro _ _ he; cases he
  | @snoc vs v _ step ih =>
    have prior := ih (fun z hz => hl z (List.mem_append_left _ hz))
    intro a b he
    rw [result_cat,result_one] at he
    rcases List.mem_append.mp he with ha|ha
    · exact prior _ _ ha
    have e := List.mem_singleton.mp ha
    cases g : v.link with
    | false => rw [e]; exact hl v (by simp) g
    | true =>
      rw [Local,if_pos g,← e] at step
      cases step.2 with
      | mp hm _ =>
        have := prior _ _ hm
        simp only [len] at this
        simp only [len]
        omega

theorem Edge.constrain (h : Edge P a v)
    (maj : ∀ z y, imp z y ∈ P → (imp z y).len ≤ n)
    (ma : ∀ z y, a = imp z y → a.len ≤ n) (heavy : n < a.len) :
    n < v.claim.len := by
  cases h with
  | major _ e _ => exact False.elim (Nat.not_le_of_lt heavy (ma _ _ e))
  | minor _ e =>
    have := maj _ _ e
    rw [len] at this
    omega
  | gen _ _ e =>
    rw [e,len]
    omega

theorem Rooted.short (h : Rooted vs) (maj : MajorBound vs n)
    (final : ∀ l v, vs = l ++ [v] → v.claim.len ≤ n)
    (he : vs = ss ++ v::tt) : v.claim.len ≤ n := by
  suffices ∀ k, ∀ p u r, r.length = k → vs = p ++ u::r → u.claim.len ≤ n by
    exact this _ _ _ _ rfl he
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro p u r hk eq
    by_cases e : r = []
    · subst r; exact final _ _ eq
    obtain ⟨mid,y,tail,rfl,edge⟩ := h p u r eq e
    have vv : vs = ((p ++ [u]) ++ mid) ++ y::tail := by simpa using eq
    have hm : ∀ a b, imp a b ∈ results ((p ++ [u]) ++ mid) → (imp a b).len ≤ n := by
      intro a b hb
      apply maj
      rw [vv,result_cat]
      exact List.mem_append_left _ hb
    have hu : ∀ a b, u.claim = imp a b → u.claim.len ≤ n := by
      intro a b hx
      rw [hx]
      apply maj
      rw [eq]
      exact List.mem_map.mpr ⟨u,List.mem_append_right _ (List.mem_cons_self ..),hx⟩
    apply Nat.le_of_not_gt
    intro hn
    have sh := ih tail.length (by simp only [List.length_append,List.length_cons] at hk; omega)
      _ _ _ rfl vv
    exact Nat.not_le_of_lt (edge.constrain hm hu hn) sh

theorem Proof.short (h : Proof C (vs ++ [v])) (hl : LeafBound (vs ++ [v]) n)
    (hv : v.claim.len ≤ n) (hw : w ∈ vs ++ [v]) : w.claim.len ≤ n := by
  obtain ⟨l,r,e⟩ := List.mem_iff_append.mp hw
  apply h.rooted.short (h.ordered.majors hl) _ e
  intro p u eq
  have h' : v = u := (List.cons.inj (List.append_inj_right' eq rfl)).1
  rwa [← h']

theorem Ordered.link_body (h : Ordered C vs) (hv : v ∈ vs) (hl : v.link = true) :
    v.seg.body = [] := by
  induction h with
  | nil => contradiction
  | snoc _ step ih =>
    rcases List.mem_append.mp hv with hv|hv
    · exact ih hv
    · cases List.mem_singleton.mp hv
      rw [Local,if_pos hl] at step
      exact step.1

theorem Proof.link_span (h : Proof C (vs ++ [v])) (hl : LeafBound (vs ++ [v]) n)
    (hv : v.claim.len ≤ n) (hw : w ∈ vs ++ [v]) (e : w.link = true) :
    Stream.span w.seg ≤ n+1 := by
  have hw' := h.short hl hv hw
  unfold Vertex.claim at hw'
  rw [Stream.span,Chunk.lines,h.ordered.link_body hw e,List.nil_append]
  simp [Words.proofWord,Words.word_length,hw']

end Blocks.Graph


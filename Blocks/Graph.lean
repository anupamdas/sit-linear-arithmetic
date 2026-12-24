import Blocks.Obligations

/-!
# Verification by lemmas and a rooted graph of applications

There are two kinds of vertex. One is a complete ordinary segment
from no hypotheses. The other is a single printed MP or Gen conclusion
whose literal operands are earlier results. The edges of the graph are
all compatible premise uses. A certificate presents one conclusion if
every vertex other than its last has an outgoing edge. This condition
is imposed only on the outer graph. Any ordinary derivation can be
checked in its entirety as the sole vertex.
-/
namespace Blocks.Graph
open SIT SIT.Form SIT.Replay

structure Vertex where
  seg : Chunk
  link : Bool
  deriving DecidableEq

def Vertex.claim (v : Vertex) := v.seg.claim
def single (a : Fm) : Vertex := ⟨⟨[],a⟩,true⟩
def unit (p : List Fm) (a : Fm) : Vertex := ⟨⟨p,a⟩,false⟩
def chunks (vs : List Vertex) := vs.map Vertex.seg
def results (vs : List Vertex) := vs.map Vertex.claim
def lines (vs : List Vertex) := flatten (chunks vs)

@[simp] theorem result_cat (vs ws : List Vertex) :
    results (vs ++ ws) = results vs ++ results ws := List.map_append
@[simp] theorem result_one (v : Vertex) : results [v] = [v.claim] := rfl
@[simp] theorem chunks_cat (vs ws : List Vertex) :
    chunks (vs ++ ws) = chunks vs ++ chunks ws := List.map_append
@[simp] theorem chunks_one (v : Vertex) : chunks [v] = [v.seg] := rfl
@[simp] theorem lines_cat (vs ws : List Vertex) :
    lines (vs ++ ws) = lines vs ++ lines ws := by
  rw [lines,lines,lines,chunks_cat,flatten_append]
@[simp] theorem lines_one (v : Vertex) : lines [v] = v.seg.lines := by
  rw [lines,chunks_one,flatten_one]

theorem result_eq (vs : List Vertex) : exports (chunks vs) = results vs := by
  simp only [exports,chunks,List.map_map]; rfl

inductive Join (Γ : List Fm) : Fm → Prop where
  | mp {a b} (major : imp a b ∈ Γ) (minor : a ∈ Γ) : Join Γ b
  | gen {a} (i : Nat) (premise : a ∈ Γ) : Join Γ (all i a)

def Local (C : Calculus Fm Nat) (Γ : List Fm) (v : Vertex) :=
  if v.link then v.seg.body = [] ∧ Join Γ v.claim
  else Derivation C [] v.seg.lines

inductive Ordered (C : Calculus Fm Nat) : List Vertex → Prop where
  | nil : Ordered C []
  | snoc {vs : List Vertex} {v : Vertex} : Ordered C vs →
      Local C (results vs) v → Ordered C (vs ++ [v])

def Formats (C : Calculus Fm Nat) :=
  C.imp = imp ∧ C.all = all

variable {C : Calculus Fm Nat} {P Q p q : List Fm} {a b f : Fm}
  {v w z : Vertex} {vs ws ss tt : List Vertex}

theorem formats_S : Formats S := ⟨rfl,rfl⟩
theorem formats_T (i : Nat) : Formats (T i) := ⟨rfl,rfl⟩

theorem Join.weaken (h : Join P a) (sub : ∀ x ∈ P, x ∈ Q) : Join Q a := by
  cases h with
  | mp u v => exact .mp (sub _ u) (sub _ v)
  | gen i u => exact .gen i (sub _ u)

theorem Join.step (h : Join P a) (hc : Formats C) : Step C P a := by
  cases h with
  | mp u v => exact .mp v (by rw [hc.1]; exact u)
  | gen i u => rw [← hc.2]; exact .gen i u

theorem Local.weaken (h : Local C P v) (sub : ∀ x ∈ P, x ∈ Q) : Local C Q v := by
  unfold Local at *
  by_cases e : v.link = true
  · rw [if_pos e] at h ⊢
    exact ⟨h.1,h.2.weaken sub⟩
  · rwa [if_neg e] at h ⊢

theorem Local.proof (h : Local C P v) (hc : Formats C) :
    Derivation C P v.seg.lines := by
  unfold Local at h
  split at h
  · rw [Chunk.lines,h.1,List.nil_append]
    exact .single (h.2.step hc)
  · exact h.weaken (by simp)

theorem Ordered.good (h : Ordered C vs) (hc : Formats C) : Good C (chunks vs) := by
  induction h with
  | nil => exact .nil
  | snoc _ ok ih =>
    rw [chunks_cat,chunks_one]
    apply ih.snoc
    rw [result_eq]
    exact ok.proof hc

theorem Ordered.concat (h : Ordered C vs) (g : Ordered C ws) :
    Ordered C (vs ++ ws) := by
  induction g with
  | nil => simpa using h
  | snoc _ ok ih =>
    rw [← List.append_assoc]
    apply ih.snoc
    rw [result_cat]
    exact ok.weaken fun _ hx => List.mem_append_right _ hx

/-- An edge into a link. The premise being tested is already an earlier
result. Any other necessary premise has to be earlier as well. -/
inductive Edge (Γ : List Fm) (a : Fm) (v : Vertex) : Prop where
  | major (link : v.link = true) {b} (e : a = imp b v.claim) (minor : b ∈ Γ)
  | minor (link : v.link = true) (major : imp a v.claim ∈ Γ)
  | gen (link : v.link = true) (i : Nat) (e : v.claim = all i a)

theorem Edge.weaken (h : Edge P a v) (sub : ∀ x ∈ P, x ∈ Q) : Edge Q a v := by
  cases h with
  | major l e m => exact .major l e (sub _ m)
  | minor l m => exact .minor l (sub _ m)
  | gen l i e => exact .gen l i e

def Later (pre : List Vertex) (a : Fm) (tail : List Vertex) :=
  ∃ mid v endv, tail = mid ++ v::endv ∧ Edge (results (pre ++ mid)) a v

def Rooted (vs : List Vertex) :=
  ∀ l v r, vs = l ++ v :: r → r ≠ [] → Later (l ++ [v]) v.claim r

theorem Later.prefix (h : Later vs a ws) (ss : List Vertex) :
    Later (ss ++ vs) a ws := by
  obtain ⟨mid,v,r,e,he⟩ := h
  refine ⟨mid,v,r,e,?_⟩
  rw [List.append_assoc,result_cat]
  exact he.weaken fun _ hx => List.mem_append_right _ hx

theorem Later.suffix (h : Later vs a ws) (ss : List Vertex) :
    Later vs a (ws ++ ss) := by
  obtain ⟨mid,v,r,rfl,he⟩ := h
  exact ⟨mid,v,r ++ ss,by simp,he⟩

theorem Rooted.one (v : Vertex) : Rooted [v] := by
  intro l u r h hn
  have := congrArg List.length h
  have := List.length_pos_iff.mpr hn
  simp only [List.length_cons,List.length_append,List.length_nil] at *
  omega

/-- An arbitrary list appended to a rooted proof receives all its old
edges. Only the old sink needs a new use. -/
theorem Rooted.extend (h : Rooted (vs ++ [v])) (g : Later (vs ++ [v]) v.claim ws)
    (cover : ∀ l w r, ws = l ++ w::r → r ≠ [] →
      Later ((vs ++ [v]) ++ (l ++ [w])) w.claim r) :
    Rooted ((vs ++ [v]) ++ ws) := by
  intro l w r eq hn
  rcases List.append_eq_append_iff.mp eq with ⟨a,hl,hw⟩|⟨a,hv,hr⟩
  · subst l
    rw [List.append_assoc]
    exact cover a w r hw hn
  · cases a with
    | nil =>
      rw [List.append_nil] at hv
      subst l
      exact cover [] w r hr.symm hn
    | cons z zs =>
      rw [List.cons_append,List.cons.injEq] at hr
      obtain ⟨rfl,rfl⟩ := hr
      by_cases hz : zs = []
      · subst zs
        have e : v = w := List.cons.inj (List.append_inj_right' hv rfl) |>.1
        rw [← hv,e.symm]
        exact g
      · exact (h _ _ _ hv hz).suffix _

theorem Rooted.gen (h : Rooted (vs ++ [v])) (i : Nat) :
    Rooted ((vs ++ [v]) ++ [single (all i v.claim)]) := by
  apply h.extend
  · exact ⟨[],_,[],rfl,.gen rfl i rfl⟩
  · intro l w r e ne
    exact (one _ l w r e ne).prefix _

theorem Rooted.mp (h : Rooted (vs ++ [v])) (g : Rooted (ws ++ [w]))
    (e : v.claim = imp w.claim b) :
    Rooted (((vs ++ [v]) ++ (ws ++ [w])) ++ [single b]) := by
  rw [List.append_assoc (vs ++ [v])]
  apply h.extend
  · refine ⟨ws ++ [w],single b,[],rfl,.major rfl e ?_⟩
    rw [result_cat,result_cat ws [w],result_one]
    simp
  intro l z r eq hn
  rcases List.append_eq_append_iff.mp eq with ⟨a,hl,hw⟩|⟨a,hv,hr⟩
  · exact False.elim (by
      have := congrArg List.length hw
      have := List.length_pos_iff.mpr hn
      simp only [List.length_cons,List.length_append,List.length_nil] at *
      omega)
  · cases a with
    | nil =>
      have := congrArg List.length hr
      have := List.length_pos_iff.mpr hn
      simp only [List.length_cons,List.length_append,List.length_nil] at *
      omega
    | cons x xs =>
      rw [List.cons_append,List.cons.injEq] at hr
      obtain ⟨rfl,rfl⟩ := hr
      by_cases hx : xs = []
      · subst xs
        have e' : w = z := (List.cons.inj (List.append_inj_right' hv rfl)).1
        refine ⟨[],single b,[],rfl,.minor rfl ?_⟩
        simp only [List.append_nil,result_cat,result_one]
        apply List.mem_append_left
        rw [e, e']
        simp [single,Vertex.claim]
      · exact ((g _ _ _ hv hx).suffix _).prefix _

end Blocks.Graph


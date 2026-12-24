import Blocks.Lanes

/-!
# Checking standard proof words, with explicit suffix-rank witnesses

The code is the original number. Existence of each of the verified
tapes follows from actual construction on every finite input. This
module also verifies combination of supplied witnesses.
-/
namespace Blocks.Plain
open SIT SIT.Form SIT.Words SIT.Replay Blocks.Stream Blocks.Graph
variable {p q : List Fm} {C : Calculus Fm Nat} {A B : Fm} {x y : Nat}

abbrev Tapes := Channel → TapeSet

def Stored (vs : List Vertex) (t : Tapes) := ∀ c, Pass c vs (t c)
def recordOf (vs : List Vertex) : Tapes := fun c => output c vs

def joins (n : Nat) (t u : Tapes) : Tapes := fun c => splice n (t c) (u c)
def lastLine (a : Fm) : Tapes := fun _ => linkTape a

def Valid (C : Calculus Fm Nat) (p : List Fm) (a : Fm) (t : Tapes) :=
  ∃ vs v, Proof C (vs ++ [v]) ∧ v.claim = a ∧ lines (vs ++ [v]) = p ∧
    Stored (vs ++ [v]) t

variable {vs ws : List Vertex} {t u : Tapes}

theorem stored (vs : List Vertex) : Stored vs (recordOf vs) := fun c => output_ok c _

theorem Stored.unique (h : Stored vs t) : t = recordOf vs :=
  funext (fun c => (h c).unique (output_ok c _))

theorem Stored.append (h : Stored vs t) (k : Stored ws u) :
    Stored (vs ++ ws) (joins (size vs) t u) := fun c => (h c).append (k c)

theorem single_line (a : Fm) : Stored [single a] (lastLine a) := fun c => singleton c a

theorem Valid.mp (h : Valid C p (imp A B) t) (g : Valid C q A u) :
    Valid C (p ++ q ++ [B]) B
      (joins (length p + length q) (joins (length p) t u) (lastLine B)) := by
  obtain ⟨vs,v,h,e,rfl,ht⟩ := h
  obtain ⟨ws,z,g,rfl,rfl,hu⟩ := g
  refine ⟨_,_,h.mp g e,rfl,by simp only [lines_cat,lines_one]; rfl,?_⟩
  have hh := (ht.append hu).append (single_line B)
  rw [size_cat] at hh
  exact hh

theorem Valid.gen (h : Valid C p A t) (i : Nat) :
    Valid C (p ++ [all i A]) (all i A) (joins (length p) t (lastLine (all i A))) := by
  obtain ⟨vs,v,h,rfl,rfl,ht⟩ := h
  exact ⟨_,_,h.gen i,rfl,by rw [lines_cat,lines_one]; rfl,ht.append (single_line _)⟩

theorem Valid.bounds (h : Valid C p A t) (c : Channel) :
    (t c).ends < proofCode p^8 ∧ (t c).apps < proofCode p^8 ∧
    (t c).dict < proofCode p^8 ∧ (t c).group < proofCode p^8 ∧
    (t c).page < proofCode p^8 := by
  obtain ⟨vs,v,_,_,rfl,ht⟩ := h
  exact (ht c).numeric

def Certified (C : Calculus Fm Nat) (x y : Nat) :=
  ∃ p a t, proofCode p = x ∧ code a = y ∧ Valid C p a t

theorem valid_iff (hc : Formats C) : (∃ t, Valid C p A t) ↔ Checks C p A := by
  rw [← verifies_iff hc]
  constructor
  · rintro ⟨t,vs,v,h,e,rfl,_⟩
    exact ⟨vs,v,h,e,rfl⟩
  · rintro ⟨vs,v,h,e,rfl⟩
    exact ⟨_,vs,v,h,e,rfl,stored _⟩

theorem certified_iff (hc : Formats C) : Certified C x y ↔ Supports C x y := by
  rw [supports_iff]
  constructor
  · rintro ⟨p,a,t,hx,hy,h⟩
    exact ⟨p,a,hx,hy,(valid_iff hc).mp ⟨t,h⟩⟩
  · rintro ⟨p,a,hx,hy,h⟩
    obtain ⟨t,g⟩ := (valid_iff hc).mpr h
    exact ⟨p,a,t,hx,hy,g⟩

theorem certified_S : Certified S x y ↔ raw x y = true :=
  (certified_iff formats_S).trans S_words

theorem certified_T (i : Nat) : Certified (T i) x y ↔
    FragCheck.checkCode (FragPresentation.admits FragLengthGraph.lengthF i) base x y = true :=
  (certified_iff (formats_T i)).trans (T_words i)

theorem certified_proves (hc : Formats C) : (∃ x, Certified C x (code A)) ↔ Proves C A := by
  rw [← checks_exists]
  constructor
  · rintro ⟨x,p,a,t,_,e,h⟩
    cases code_inj e
    exact ⟨p,(valid_iff hc).mp ⟨_,h⟩⟩
  · rintro ⟨p,h⟩
    obtain ⟨t,g⟩ := (valid_iff hc).mpr h
    exact ⟨_,p,A,t,rfl,rfl,g⟩

end Blocks.Plain


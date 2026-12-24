import Blocks.SCheck
import Blocks.Search

/-!
# An executable specification of the finite search

The functional program specifies expansion by bounded readout and hence
can be inefficient on a tree implementation. The paper uses a table of
nodes, comparing nodes bottom up, to run the same test in single
exponential time. The running-time analysis is separate from this file.
-/

namespace Blocks.Search
open SIT SIT.Form SIT.Replay SIT.Words

variable {P F a r : List Fm} {V : Fm → Prop} {f : Fm} {u : Trial} {k n : Nat}

def allShort (k : Nat) :=
  (List.range (2^(4*k+1))).filterMap Decode.decodeFormula

theorem short_iff : f ∈ allShort k ↔ f.len ≤ k := by
  simp only [allShort,List.mem_filterMap,List.mem_range,Decode.decodeFormula_iff]
  have h := Nat.ne_of_gt (pack_pos (word f))
  change code f ≠ 0 at h
  constructor
  · rintro ⟨_,e,rfl⟩
    rw [← Nat.log2_lt h,code_log2] at e
    omega
  · intro he
    exact ⟨code f,(Nat.log2_lt h).mp (by rw [code_log2]; omega),rfl⟩

def candidates (P F : List Fm) (k : Nat) (u : Trial) : List Fm :=
  P ++ (F ++ (allShort k ++
    (List.range ((fixed u.lits).length + u.count)).filterMap
      (readAt u.lits u.rows (2^u.width))))

theorem candidates_iff : f ∈ candidates P F k u ↔ Universe P F k u f := by
  simp only [candidates,List.mem_append,short_iff,List.mem_filterMap,List.mem_range,
    Universe,Trial.Shows]

def saturate : Nat → List Fm → List Fm → List Fm
  | 0,a,_ => a
  | n+1,a,r =>
      let new := r.filter (checkStep a)
      if new.isEmpty then a
      else saturate n (a ++ new) (r.filter (fun x => !(checkStep a x)))

structure Partial (P : List Fm) (V : Fm → Prop) (a r : List Fm) : Prop where
  init : ∀ z ∈ P, z ∈ a
  trueSoFar : ∀ z ∈ a, Reach P V z
  legit : ∀ z ∈ r, V z
  cover : ∀ z, V z → z ∈ a ∨ z ∈ r

theorem Partial.finished (h : Partial P V a r)
    (stop : ∀ z ∈ r, ¬ checkStep a z = true) : f ∈ a ↔ Reach P V f := by
  refine ⟨h.trueSoFar f,?_⟩
  have close : ∀ z, V z → Step S a z → z ∈ a := by
    intro z hz s
    exact (h.cover z hz).resolve_right (fun hr => stop _ hr (checkStep_iff.mpr s))
  intro hr
  induction hr with
  | initial hp => exact h.init _ hp
  | ax hv ha => exact close _ hv (.ax ha)
  | mp hv _ _ hm hi => exact close _ hv (.mp hm hi)
  | gen hv _ hg => exact close _ hv (.gen _ hg)

theorem Partial.advance (h : Partial P V a r) :
    Partial P V (a ++ r.filter (checkStep a)) (r.filter (fun x => !(checkStep a x))) := by
  constructor
  · exact fun _ hz => List.mem_append_left _ (h.init _ hz)
  · intro z hz
    rcases List.mem_append.mp hz with ha|hr
    · exact h.trueSoFar _ ha
    obtain ⟨hr,hs⟩ := List.mem_filter.mp hr
    have v := h.legit z hr
    cases checkStep_iff.mp hs with
    | ax ha => exact .ax v ha
    | mp hm hi => exact .mp v (h.trueSoFar _ hm) (h.trueSoFar _ hi)
    | gen _ hg => exact .gen v (h.trueSoFar _ hg)
  · exact fun _ hz => h.legit _ (List.mem_filter.mp hz).1
  · intro z hz
    rcases h.cover z hz with ha|hr
    · exact .inl (List.mem_append_left _ ha)
    cases g : checkStep a z with
    | true => exact .inl (List.mem_append_right _ (List.mem_filter.mpr ⟨hr,g⟩))
    | false => exact .inr (List.mem_filter.mpr ⟨hr,by simp [g]⟩)

theorem saturate_iff (h : Partial P V a r) (hn : r.length ≤ n) :
    f ∈ saturate n a r ↔ Reach P V f := by
  induction n generalizing a r with
  | zero =>
    exact h.finished (fun _ hr => False.elim (by have := List.length_pos_of_mem hr; omega))
  | succ n ih =>
    by_cases stop : r.filter (checkStep a) = []
    · rw [saturate]
      simpa only [stop,List.isEmpty_nil,if_true] using
        (h.finished (f := f) (List.filter_eq_nil_iff.mp stop))
    · have pos := List.exists_mem_of_ne_nil _ stop
      obtain ⟨x,hx⟩ := pos
      obtain ⟨hr,he⟩ := List.mem_filter.mp hx
      have lt : (r.filter (fun x => !(checkStep a x))).length < r.length :=
        List.length_filter_lt_length_iff_exists.mpr ⟨x,hr,by simp [he]⟩
      have e : (r.filter (checkStep a)).isEmpty = false := by simp; exact ⟨x,hr,he⟩
      simpa only [saturate,e,Bool.false_eq_true,if_false] using
        ih h.advance (by omega)

def solves (P F : List Fm) (k : Nat) (u : Trial) : Bool :=
  let r := candidates P F k u
  let known := saturate r.length P r
  F.any (fun f => decide (f ∈ known))

theorem solves_iff : solves P F k u = true ↔ ∃ f ∈ F, Reach P (Universe P F k u) f := by
  have h : Partial P (Universe P F k u) P (candidates P F k u) :=
    ⟨fun _ e => e,fun _ e => .initial e,fun _ e => candidates_iff.mp e,
     fun _ e => .inr (candidates_iff.mpr e)⟩
  simp only [solves,List.any_eq_true,decide_eq_true_eq,saturate_iff h (Nat.le_refl _)]

def search (P F : List Fm) (k : Nat) : Bool :=
  (List.range (k+1)).any fun w =>
    (List.range (2^k)).any fun x =>
      (List.range (k+1)).any fun n =>
        (List.range (2^k)).any fun y => solves P F k ⟨w,x,n,y⟩

theorem search_iff : search P F k = true ↔ Accept P F k := by
  simp only [search,List.any_eq_true,List.mem_range,Nat.lt_succ_iff,solves_iff]
  constructor
  · rintro ⟨w,hw,x,hx,n,hn,y,hy,g⟩
    exact ⟨⟨w,x,n,y⟩,⟨hw,hx,hn,hy⟩,g⟩
  · rintro ⟨⟨w,x,n,y⟩,⟨hw,hx,hn,hy⟩,g⟩
    exact ⟨w,hw,x,hx,n,hn,y,hy,g⟩

theorem rejects {Γ : Fm → Prop} (hg : Closed Γ) (hp : ∀ z ∈ P, Γ z)
    (hf : ∀ z ∈ F, ¬ Γ z) (k : Nat) : search P F k = false := by
  cases e : search P F k with
  | false => rfl
  | true => exact False.elim (rejection hg hp hf k (search_iff.mp e))

theorem search_compression {p : List Fm} (d : Derivation S P p)
    (ha : f ∈ p) (hf : f ∈ F) (h : start P F ≤ bits (cost weight p)) :
    ∃ k, search P F k = true ∧
      bits (cost weight p)*k ≤ allowance recordFactor*cost weight p := by
  obtain ⟨k,hk,hc⟩ := compression d ha hf h
  exact ⟨k,search_iff.mpr hk,hc⟩

end Blocks.Search


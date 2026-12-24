import Bridge.ReplayRows

/-! # Resolve overlapping axiom schemes by a fixed finite priority -/
namespace SIT.Sharp.Recast.Padded
open Sharp.Padded
variable [View]
open FragDef

variable {I : Type} {m : World} {p b : m.R.Word} {Γ : Ctx m.D}
    {W : List Nat} {d k : Nat} {u : Build.Data p d W}

private def prefer (R : I → Rows m) : List I → Rows m
  | [] => fun _ _ _ => False
  | i::is => fun r a w => R i r a w ∨ ((¬∃ y, R i r a y) ∧ prefer R is r a w)

omit [View] in
private theorem prefer_read (ls : List I) (R : I → Rows m)
    (h : ∀ i ∈ ls, RowReader m Γ p (R i)) : RowReader m Γ p (prefer R ls) := by
  induction ls with
  | nil =>
    intro Δ _ _ _ _ _ ha _ _ _
    exact (ha.toWordDef.eq ha.toWordDef).neg.congr (by simp [prefer])
  | cons i is ih =>
    rw [List.forall_mem_cons] at h
    intro Δ t e r a hr ha seg F hF
    have none := (h.1 e hr ha seg (F:=fun _ w => w=w)
      (fun {_ _} _ {_} hw => hw.eq hw)).neg
    refine ((h.1 e hr ha seg hF).or (none.and (ih h.2 e hr ha seg hF))).congr ?_
    intro z
    simp only [prefer,and_true]
    constructor
    · rintro (⟨w,p,f⟩|⟨no,w,p,f⟩)
      · exact ⟨w,.inl p,f⟩
      exact ⟨w,.inr ⟨no,p⟩,f⟩
    · rintro ⟨w,p|⟨no,p⟩,f⟩
      · exact .inl ⟨w,p,f⟩
      exact .inr ⟨no,w,p,f⟩

omit [View] in
private theorem prefer_mem {ls : List I} {R : I → Rows m} {r a w : m.R.Word}
    (h : prefer R ls r a w) : ∃ i ∈ ls, R i r a w := by
  induction ls with
  | nil => exact h.elim
  | cons i is ih =>
    rcases h with h|⟨_,h⟩
    · exact ⟨i,List.mem_cons_self ..,h⟩
    obtain ⟨j,mj,e⟩ := ih h
    exact ⟨j,List.mem_cons_of_mem i mj,e⟩

omit [View] in
private theorem prefer_total {ls : List I} {R : I → Rows m} {r a : m.R.Word}
    (h : ∃ i ∈ ls, ∃ w, R i r a w) : ∃ w, prefer R ls r a w := by
  induction ls with
  | nil => simp at h
  | cons i is ih =>
    by_cases f : ∃ w, R i r a w
    · obtain ⟨w,e⟩ := f
      exact ⟨w,.inl e⟩
    obtain ⟨j,hj,g⟩ := h
    rcases List.mem_cons.mp hj with rfl|e
    · exact (f g).elim
    obtain ⟨w,v⟩ := ih ⟨_,e,g⟩
    exact ⟨w,.inr ⟨f,v⟩⟩

theorem select (ls : List I) (R : I → Rows m)
    (read : ∀ i ∈ ls, RowReader m Γ p (R i))
    (fit : ∀ i ∈ ls, Fits p k (R i))
    (uniq : ∀ i ∈ ls, Unique p (R i))
    (give : ∀ i ∈ ls, ∀ {r a w}, m.stream.segment p r a → Chronological.Axiom a →
      R i r a w → Delivers b (fun _ => False) (u.lifted a) w)
    (cover : ∀ {r a}, m.stream.segment p r a → Chronological.Axiom a →
      ∃ i ∈ ls, ∃ w, R i r a w) :
    ∃ U, RowReader m Γ p U ∧ AxKit b u k U := by
  refine ⟨_,prefer_read ls R read,?_,?_,?_⟩
  · intro r a seg v h
    obtain ⟨i,hi,e⟩ := prefer_mem h
    exact fit _ hi seg e
  · clear read fit give cover
    induction ls with
    | nil => exact fun {_ _} _ {_ _} h => h.elim
    | cons i is ih =>
      rw [List.forall_mem_cons] at uniq
      intro r a seg v w f g
      rcases f with f|⟨n,f⟩ <;> rcases g with g|⟨q,g⟩
      · exact uniq.1 seg f g
      · exact (q ⟨_,f⟩).elim
      · exact (n ⟨_,g⟩).elim
      exact ih uniq.2 seg f g
  · intro r a seg ax
    obtain ⟨w,h⟩ := prefer_total (cover seg ax)
    obtain ⟨i,hi,e⟩ := prefer_mem h
    exact ⟨w,h,give _ hi seg ax e⟩

end SIT.Sharp.Recast.Padded

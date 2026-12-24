import Rank.Cells

/-!
# Placing the two suffix levels in disjoint fields
-/

namespace Rank.Engine

open SIT SIT.FragBuss SIT.FragDef SIT.Semantics Blocks.Parser
noncomputable section
variable {m : Engine} {r : m.Page} {c : Blocks.Plain.Channel} {L : Book r c} {i j k x y z d t : m.X} {T : m.X → m.X → Prop}

open Blocks.Plain

structure Plan (r : m.Page) (d : m.X) (T : m.X → m.X → Prop) : Prop where
  sharp : m.Scan (fun a : m.X × m.X => T a.1 a.2)
  value : ∀ i x, Start r d i → T i x → x ≤ r.m
  unique : ∀ i x y, Start r d i → T i x → T i y → x = y

def Submission (r : m.Page) (d : m.X) (T : m.X → m.X → Prop) (t : m.X) :=
  (∀ i, Start r d i → ∀ x, T i x → r.cell t i x) ∧ (∀ b, Sharp.Bit m.R t b → Near r d b)

def Request (r : m.Page) (d : m.X) (T : m.X → m.X → Prop) (b v : m.X) :=
  ∃ i, i < r.m ∧ Start r d i ∧ b = r.place i ∧ T i v

theorem places_disjoint (l : r.width ≤ d) (a : Mult d i) (b : Mult d j)
    (e : i < j) : r.place i+r.width ≤ r.place j := by
  rw [place,place]
  counting [a.gap b e,nn d]

theorem Plan.requests (p : Plan r d T) (s : Setup r) (g : 0 < d) (l : r.width ≤ d) :
    Fields (r.base+16*r.m) r.m r.width (Request r d T) := by
  constructor
  · unfold Request
    apply s.small.ex_lt
    apply Scan.and
    · apply s.start_scan g; scanning
    apply Scan.and
    · simp only [place]
      scanning
    · apply p.sharp.pair <;> scanning
  · rintro _ v ⟨i,j,z,rfl,q⟩
    have a := p.value _ _ z q
    exact ⟨s.place_bound j.le,a,by rw [width,ell]; exact (lmono a).trans le_self_add⟩
  · rintro _ x _ y ⟨i,_,a,rfl,t⟩ ⟨j,_,b,rfl,v⟩
    rcases lt_trichotomy i j with e|rfl|e
    · exact .inl (places_disjoint l a.2 b.2 e)
    · exact .inr (.inr ⟨rfl,p.unique _ _ _ a t v⟩)
    · exact .inr (.inl (places_disjoint l b.2 a.2 e))

theorem Setup.base_small (s : Setup r) : Small r.base := by
  rw [base]
  exact ((length_small r.p).mono (show r.b ≤ m.R.len r.p by
    counting [s.room,nn r.m,nn r.b])).scale 32

theorem Plan.submit (p : Plan r d T) (s : Setup r) (g : 0 < d) (l : r.width ≤ d)
    (u : m.Upper) : ∃ t, m.R.len t ≤ r.base+16*r.m ∧ Submission r d T t := by
  have sm : Small (r.base+16*r.m) := s.base_small.add (s.small.scale 16)
  obtain ⟨t,b,h,e⟩ := (p.requests s g l).store u sm s.small
  refine ⟨t,b,fun i a x q => s.cell_iff.mpr ⟨p.value _ _ a q,h _ _ ⟨i,a.1,a,rfl,q⟩⟩,?_⟩
  intro k f
  obtain ⟨_,_,⟨i,_,a,rfl,_⟩,w⟩ := e k f
  exact ⟨i,a,w⟩

def Group (L : Book r c) (i x : m.X) :=
  ∃ k, k ≤ r.m ∧ Floor i r.page k ∧ ∃ j, j ≤ r.m ∧
    min (k+r.page) r.m = j ∧ L.Delta i j x

def PageValue (L : Book r c) (i x : m.X) := L.Delta i r.m x

theorem group_eq (a : i ≤ r.m) (l : Floor i r.page k) :
    Group L i x ↔ L.Delta i (min (k+r.page) r.m) x := by
  constructor
  · rintro ⟨y,_,u,j,_,rfl,d⟩
    rw [l.unique u]
    exact d
  · exact fun h => ⟨k,l.2.1.trans a,l,_,min_le_right ..,rfl,h⟩

theorem Setup.group_plan (s : Setup r) (L : Book r c) : Plan r r.group (Group L) := by
  constructor
  · have e (i x : m.X) : Group L i x ↔ ∃ k, k ≤ r.m ∧
          m.lang.gridPoint r.p i r.page k ∧ ∃ j, j ≤ r.m ∧ min (k+r.page) r.m = j ∧
            L.Delta i j x := by
      unfold Group
      apply exists_congr
      intro k
      exact and_congr_right (fun h => and_congr_left' (floor_iff (h.trans s.mroom) s.pp).symm)
    simp only [e]
    apply s.small.ex
    apply Scan.and
    · read_all [Language.gridPoint,Language.allOf,Language.every,List.foldr_cons,
        List.foldr_nil,id_eq,Language.multiple]
      scanning
    apply s.small.ex
    apply Scan.and
    · apply Local.short <;> scanning
    · apply L.delta <;> scanning
  · rintro _ _ _ ⟨_,_,_,_,_,_,d⟩
    exact d.bound
  · intro i x y a h g
    obtain ⟨k,l⟩ := floor_exists (s.small.mono a.1.le) s.pp
    exact ((group_eq a.1.le l).mp h).unique ((group_eq a.1.le l).mp g)

theorem page_plan (L : Book r c) : Plan r r.page (PageValue L) :=
  ⟨by unfold PageValue; apply L.delta <;> scanning,
    fun _ _ _ h => Ledger.Delta.bound h,fun _ _ _ _ h g => Ledger.Delta.unique h g⟩


end
end Rank.Engine


import Bridge.NameShort

/-! # Derive all requested type certificates for a printed name

If the comparison name would exceed the original name in size,
the index is one of 0 through 3. The fixed first block handles
these cases independently of any padding or table capacity.
-/
namespace SIT.Sharp.Recast.Node.Projection.Tool
variable [View]
open Semantics Form Words FragModal FragDef
open Syntax (printed block)
open Names (wrappedWord Fits)
noncomputable section
variable {m : World} {W : List Nat} {q x y p : m.R.Word} {d : Nat}
    {u : Build.Data p d W} {i j : Nat} {k : Field} (P : Tool W)

theorem supply (hy : u.name x (wrappedWord W y)) (hq : Good q)
    (hs : ∀ j ∈ [1,2,3,4], x ≠ m.R.word (varWord j) →
      m.O.le (m.R.emb (j+1)) (m.h.size x) →
      m.stream.member q (Names.separated (wrappedWord W y) (m.R.word (word (ref W j)))))
    (fy : (Syntax.exam m).form y) :
    Good (q ⋄ block (fun _ => y) P.short) ∧
    Supplied W x y (q ⋄ block (fun _ => y) P.short) := by
  obtain ⟨ok,all⟩ := P.short_ok m q y hq fy
  refine ⟨ok,?_⟩
  intro j hj ne
  by_cases h : m.O.le (m.R.emb (j+1)) (m.h.size x)
  · exact m.stream.member_left (hs _ hj ne h)
  have idx := hy
  obtain ⟨a,ha,_⟩ := idx
  rw [ha.size,← m.R.add_emb,m.h.add_eq,m.h.emb_one] at h
  have small : m.R.LT a (m.R.emb j) := fun e => h (add_r m.h e _)
  obtain ⟨i,hi,rfl⟩ := m.R.small _ _ (m.R.le_of_lt small)
  have ex := ha.inj (Sharp.Names.Index.standard m i)
  subst x
  have ij : i ≠ j := by rintro rfl; exact ne rfl
  have top : j ≤ 4 := by
    simp only [tests,List.mem_cons,List.not_mem_nil,or_false] at hj
    rcases hj with rfl|rfl|rfl|rfl <;> decide
  have mem : (i,j) ∈ smallSet :=
    List.mem_filter.mpr ⟨List.mem_flatMap.mpr ⟨i,List.mem_range.mpr (by omega),
      List.mem_map.mpr ⟨j,hj,rfl⟩⟩,bne_iff_ne.mpr ij⟩
  have v : wrappedWord W y = m.R.word (word (ref W i)) := Names.Graph.standard u.names i hy
  rw [v,diff_word]
  exact all (i,j) mem

omit [View] in
theorem series_ok {α : Type} {g : α → m.R.Word} {A : m.R.Word → Prop}
    {E : α → Prop} {D : α → m.R.Word} (as : List α)
    (grow : ∀ {q}, A q → ∀ t, A (q ⋄ t))
    (step : ∀ i ∈ as, ∀ {q}, Good q → A q →
      Good (q ⋄ g i) ∧ (E i → m.stream.member (q ⋄ g i) (D i)))
    (hq : Good q) (ha : A q) :
    Good (q ⋄ series g as) ∧ ∀ i ∈ as, E i → m.stream.member (q ⋄ series g as) (D i) := by
  induction as generalizing q with
  | nil => rw [series,rightId]; exact ⟨hq,by simp⟩
  | cons i as ih =>
    have t := step i (by simp) hq ha
    have u := ih (fun j hj => step j (List.mem_cons_of_mem _ hj)) t.1 (grow ha _)
    rw [series,← assoc]
    refine ⟨u.1,?_⟩
    intro j hj e
    rcases List.mem_cons.mp hj with rfl|h
    · exact m.stream.member_left (t.2 e)
    · exact u.2 _ h e

theorem denies (hq : Good q) (hs : Supplied W x y q) (fy : (Syntax.exam m).form y) :
    Good (q ⋄ series (P.deny x y) tests) ∧ ∀ j ∈ tests, guard x j →
      m.stream.member (q ⋄ series (P.deny x y) tests) (denial j (wrappedWord W y)) := by
  refine series_ok (A:=Supplied W x y) tests ?_ ?_ hq hs
  · exact fun h _ j hj g => m.stream.member_left (h j hj g)
  intro j hj q h s
  unfold deny
  split
  · rename_i g
    have f := P.intro j h fy
    have t := P.exclude hj f.1 fy (lit_form m W j) (lit_eq m W j)
      (m.stream.accept_member _ f) (m.stream.member_left (by rw [lit_eq]; exact s j hj g))
    rw [← assoc]
    exact ⟨t.1,fun _ => m.stream.accept_member _ t⟩
  · rename_i n
    rw [rightId]
    exact ⟨h,fun g => False.elim (n g)⟩

omit [View] in
theorem subtests (hk : k ∈ requests) (h : j ∈ forbidden k) : j ∈ tests := by
  simp only [requests,List.mem_cons,List.not_mem_nil,or_false] at hk
  rcases hk with rfl|rfl|rfl
  · exact False.elim (List.not_mem_nil h)
  · exact List.mem_cons.mpr (Or.inl (List.mem_singleton.mp h))
  · exact h

omit [View] in
theorem guarded (hk : k ∈ requests) (h : k.valid m x) : allGuard x k := by
  intro j hj
  simp only [requests,List.mem_cons,List.not_mem_nil,or_false] at hk
  rcases hk with rfl|rfl|rfl
  · exact False.elim (List.not_mem_nil hj)
  · obtain rfl := List.mem_singleton.mp hj
    exact h.2
  · simp only [forbidden,List.mem_cons,List.not_mem_nil,or_false] at hj
    rcases hj with rfl|rfl|rfl|rfl
    · exact h.2.1
    · exact h.2.2.1
    · exact h.2.2.2.1
    · exact h.2.2.2.2

def Source (W : List Nat) (x y q : m.R.Word) :=
  m.stream.member q (Names.certificate (Names.truth (x=m.R.word [.v])) (wrappedWord W y)) ∧
  ∀ j ∈ tests, guard x j → m.stream.member q (denial j (wrappedWord W y))

theorem lifts (hq : Good q) (hs : Source W x y q) (fy : (Syntax.exam m).form y) :
    Good (q ⋄ series (P.lift x y) requests) ∧ ∀ k ∈ requests, k.valid m x →
      m.stream.member (q ⋄ series (P.lift x y) requests) (k.line (wrappedWord W y)) := by
  refine series_ok (A:=Source W x y) requests ?_ ?_ hq hs
  · exact fun h _ => ⟨m.stream.member_left h.1,fun j hj g => m.stream.member_left (h.2 j hj g)⟩
  intro k hk q h s
  unfold lift
  split
  · rename_i g
    have t := P.run hk h fy s.1 (fun j hj => s.2 _ (subtests hk hj) (g _ hj))
    exact ⟨t.1,fun _ => m.stream.accept_member _ t⟩
  · rename_i n
    rw [rightId]
    exact ⟨h,fun g => False.elim (n (guarded hk g))⟩

theorem project_ok (hy : u.name x (wrappedWord W y)) (hq : Good q)
    (hc : m.stream.member q (Names.certificate (Names.truth (x=m.R.word [.v])) (wrappedWord W y)))
    (hs : ∀ j ∈ [1,2,3,4], x ≠ m.R.word (varWord j) →
      m.O.le (m.R.emb (j+1)) (m.h.size x) →
      m.stream.member q (Names.separated (wrappedWord W y) (m.R.word (word (ref W j))))) :
    Good (q ⋄ P.project x y) ∧ CertTape.Projected u x (q ⋄ P.project x y) := by
  have fy : (Syntax.exam m).form y := by
    obtain ⟨i,_,l,ty⟩ := hy
    exact (Names.Raw.valid (W:=W) (u:=y) u.names l ty).1
  have a := P.supply hy hq hs fy
  have b := P.denies a.1 a.2 fy
  have c := P.lifts (x:=x) b.1 ⟨m.stream.member_left (m.stream.member_left hc),b.2⟩ fy
  rw [project,← assoc,← assoc]
  refine ⟨c.1,?_⟩
  intro v hv
  rw [Names.Graph.unique u.names hv hy]
  exact c.2


variable {Γ : Ctx m.D} {X Y : WFn m.h Γ} {G : Γ.X → m.R.Word → Prop}

def Read (m : World) (Γ : Ctx m.D) (V : WFn m.h Γ) :=
  ∀ ⦃G : Γ.X → m.R.Word → Prop⦄,
    (∀ {U : WFn m.h Γ}, WordDef m Γ U → Pred m.O Γ (fun y => G y (U y))) →
    Pred m.O Γ (fun y => G y (V y))

omit [View] in
theorem known (h : WordDef m Γ X) : Read m Γ X := fun {_} f => f h

omit [View] in
theorem Read.cat (h : Read m Γ X) (k : Read m Γ Y) : Read m Γ (fun i => X i ⋄ Y i) := by
  intro F f
  apply h (G:=fun i x => F i (x ⋄ Y i))
  intro V hv
  exact k (G:=fun i y => F i (V i ⋄ y)) (fun hy => f (hv.cat hy))

omit [View] in
theorem Read.series {α : Type} (xs : List α) {v : Γ.X → α → m.R.Word}
    (h : ∀ i, Read m Γ (fun y => v y i)) : Read m Γ (fun i => series (v i) xs) := by
  induction xs with
  | nil => exact known (.empty m Γ)
  | cons i _ ih => exact (h i).cat ih

omit [View] in
theorem Read.ite {A : Rel Γ} [∀ y, Decidable (A y)] (ha : Pred m.O Γ A)
    (h : Read m Γ X) (k : Read m Γ Y) :
    Read m Γ (fun y => if A y then X y else Y y) := by
  intro F f
  refine ((ha.and (h f)).or (ha.neg.and (k f))).congr ?_
  intro y
  by_cases a : A y <;> simp [a]

omit [View] in
theorem guard_def (hx : WordDef m Γ X) (j : Nat) :
    Pred m.O Γ (fun y => guard (X y) j) := (hx.eq (.word _ _ _)).neg

omit [View] in
theorem all_def (hx : WordDef m Γ X) (js : List Nat) :
    Pred m.O Γ (fun y => ∀ j ∈ js, guard (X y) j) := by
  induction js with
  | nil => exact (hx.eq hx).congr (fun _ => by simp)
  | cons j js ih => exact ((guard_def hx j).and ih).congr (fun _ => by simp)

theorem deny_def (hx : WordDef m Γ X) (hy : WordDef m Γ Y) (j : Nat) :
    Read m Γ (fun i => P.deny (X i) (Y i) j) := by
  classical
  have a := WordDef.block (f:=fun i _ => Y i) (fun _ => hy) (P.introRows j)
  have t : WordDef m Γ (fun _ => lit m W j) := .word m Γ _
  have b := WordDef.block (f:=fun i => Names.args (Y i) (lit m W j))
    (Names.args.defn hy t) (P.denyRows j)
  exact Read.ite (guard_def hx j) (known (a.cat b)) (known (.empty m Γ))

theorem lift_def (hx : WordDef m Γ X) (hy : WordDef m Γ Y) (k : Field) :
    Read m Γ (fun i => P.lift (X i) (Y i) k) := by
  classical
  unfold lift
  apply Read.ite (A:=fun i => allGuard (X i) k) (all_def hx (forbidden k)) _ (known (.empty m Γ))
  intro F f
  exact Names.branches (hx.eq (.word _ _ [.v]))
    (F:=fun i z => F i (block (fun _ => Y i) (P.rows k z)))
    (fun _ => f (WordDef.block (f:=fun i _ => Y i) (fun _ => hy) _))

theorem project_bind (hx : WordDef m Γ X) (hy : WordDef m Γ Y)
    (h : ∀ {V : WFn m.h Γ}, WordDef m Γ V → Pred m.O Γ (fun y => G y (V y))) :
    Pred m.O Γ (fun y => G y (P.project (X y) (Y y))) := by
  have a := known (WordDef.block (f:=fun i _ => Y i) (fun _ => hy) P.short)
  have b := Read.series tests (v:=fun i => P.deny (X i) (Y i)) (P.deny_def hx hy)
  have c := Read.series requests (v:=fun i => P.lift (X i) (Y i)) (P.lift_def hx hy)
  exact (a.cat (b.cat c)) h

def sum {α : Type} (c : α → Nat) : List α → Nat
  | [] => 0
  | j :: js => c j + sum c js

def bound (W : List Nat) (j : Nat) :=
  max (Names.layout W).rate (word (body W (SIT.Names.encode j))).length

def denyRate (j : Nat) := Model.cost (P.introRows j) * ((Names.layout W).rate + 1) +
  Model.cost (P.denyRows j) * (bound W j + 1)

def liftRate (k : Field) :=
  Names.Programs.high (fun z => Model.cost (P.rows k z)) * ((Names.layout W).rate + 1)

def rate := Model.cost P.short * ((Names.layout W).rate + 1) +
  (sum P.denyRate tests + sum P.liftRate requests)

omit [View] in
theorem sum_fits {α : Type} {c : α → Nat} {v : α → m.R.Word} {l : m.D}
    (h : ∀ i, Fits (c i) l (v i)) (xs : List α) :
    Fits (sum c xs) l (series v xs) := by
  induction xs with
  | nil => exact Fits.empty ..
  | cons j js ih => exact (h j).append ih

theorem deny_fits {l : m.D} (hl : m.O.le m.O.one l) (hy : Fits (Names.layout W).rate l y)
    (x : m.R.Word) (j : Nat) : Fits (P.denyRate j) l (P.deny x y j) := by
  have t : Fits (bound W j) l (lit m W j) := by
    unfold lit
    apply Fits.mono _ (Nat.le_max_right ..)
    rw [Fits,size_word]
    have e := m.R.mul_le_mul_left (m.R.emb (word (body W (SIT.Names.encode j))).length)
      (show m.O.le (m.R.emb 1) l by rwa [m.h.emb_one])
    rwa [m.R.mul_one] at e
  unfold deny
  split
  · apply Fits.append (Fits.block _ hl (f:=fun _ => y) (fun _ => hy))
    apply Fits.block _ hl
    intro i
    cases i
    · exact hy.mono (Nat.le_max_left ..)
    · exact t
  · exact Fits.empty ..

theorem lift_fits {l : m.D} (hl : m.O.le m.O.one l) (hy : Fits (Names.layout W).rate l y)
    (x : m.R.Word) (k : Field) : Fits (P.liftRate k) l (P.lift x y k) := by
  unfold lift
  split
  · apply Fits.mono (Fits.block _ hl (f:=fun _ => y) (fun _ => hy))
    exact Nat.mul_le_mul_right _ (Names.Programs.below (fun z => Model.cost (P.rows k z)) _)
  · exact Fits.empty ..

theorem project_fits (hy : u.name x (wrappedWord W y)) :
    m.O.le (m.h.size (P.project x y)) (Padded.width P.rate x) := by
  have t : Fits (Names.layout W).rate (m.O.succ (m.h.size x)) y :=
    m.R.trans ((size_le ..).mpr (FragWord.Word.right_le_cat_scale m.ind _ _))
      (m.R.trans (Names.Graph.bound u.names hy) (m.R.mul_le_mul_left _ (le_add m.h _ _)))
  have l := m.h.discrete.one_le (m.h.discrete.succ_ne_zero (m.h.size x))
  rw [Padded.width,← m.h.mul_eq]
  exact (Fits.block P.short l (f:=fun _ => y) (fun _ => t)).append
    ((sum_fits (c:=P.denyRate) (v:=P.deny x y) (P.deny_fits l t x) tests).append
      (sum_fits (c:=P.liftRate) (v:=P.lift x y) (P.lift_fits l t x) requests))

end
end SIT.Sharp.Recast.Node.Projection.Tool

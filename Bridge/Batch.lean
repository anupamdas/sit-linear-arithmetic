import Bridge.IssueRun

/-!
# Finitely many name comparisons in a certificate row

Each pair receives a fixed multiple of one plus the source word length.
The induction on the list is purely external. Arbitrary unary indices in
a model are handled separately by the sharp grid induction in issue_run.
-/
namespace SIT.Sharp.Recast.Names
variable [View]
open FragDef Semantics Build Padded Sharp.Padded
noncomputable section
variable {m : World} {Γ : Ctx m.D} {p B q out : m.R.Word}
    {d : Nat} {W : List Nat} {u : Data p d W} {a N : m.D}
    {σ : Val m.D} {x : Γ.X} {C tok : m.D → m.D → Prop} {keep : m.D → Prop}
    {I : Type} {H : I → Request m → Prop}

def Programs.batchRate (g : Programs W) (n : Nat) := (g.rate * (4*(289*289)*2)) * n

def stop (g : Programs W) (m : World) (n : Nat) (a x : m.D) :=
  m.O.add a (m.O.mul (m.R.emb (g.batchRate n)) (m.O.succ x))

theorem stop.zero (g : Programs W) (m : World) (a x : m.D) : stop g m 0 a x = a := by
  rw [stop,Programs.batchRate,Nat.mul_zero,m.h.emb_zero,m.h.discrete.mul_comm,
    m.h.discrete.mul_zero,m.h.discrete.add_zero]

theorem stop.succ (g : Programs W) (m : World) (n : Nat) (a x : m.D) :
    stop g m (n+1) a x = stop g m n (stop g m 1 a x) x := by
  unfold stop Programs.batchRate
  rw [Nat.mul_succ,Nat.mul_one,Nat.add_comm (_ * n),← m.R.add_emb,
    ← m.h.mul_eq,m.R.add_mul,m.h.add_eq,m.h.mul_eq,m.h.mul_eq,
    m.h.discrete.add_assoc]

theorem stop.num (g : Programs W) (n : Nat) {a x : Fn Γ}
    (ha : Num m.O Γ a) (hx : Num m.O Γ x) :
    Num m.O Γ (fun y => stop g m n (a y) (x y)) :=
  ha.add ((Num.emb m.h Γ (g.batchRate n)).mul hx.succ)

def batch (g : Programs W) (u : Data p d W) (xs : List I)
    (H : I → Request m → Prop) (a x : m.D) : Script m :=
  match xs with
  | [] => Padded.one m a a m.stream.empty
  | i::is => union (issue g u (H i) a (stop g m 1 a x))
      (batch g u is H (stop g m 1 a x) x)

private theorem area (g : Programs W) {i j x : m.D} (hi : m.O.le i x) (hj : m.O.le j x) :
    let n := m.O.succ (m.O.len (m.O.add i j))
    m.O.le (m.O.mul n (m.O.mul (m.R.emb g.rate) n))
      (m.O.mul (m.R.emb (g.batchRate 1)) (m.O.succ x)) := by
  let h := m.h.discrete
  have e : m.O.le (m.O.succ (m.O.add i j)) (m.R.mulFn (m.R.emb 2) (m.O.succ x)) := by
    rw [m.R.two_mul,m.h.add_eq,Functional.Ops.succ,Functional.Ops.succ,← h.add_assoc]
    exact add_r m.h (m.R.trans (add_r m.h (m.R.trans hi (le_add m.h x m.O.one)) j) (add_l m.h _ hj)) _
  have u := Budget.nameGrid m.h (h.refl (m.O.len (m.O.add i j)))
  have y := m.R.mul_le_mul_left (m.R.emb (4*(289*289))) e
  rw [← m.R.mul_assoc,m.R.mul_emb,m.h.mul_eq,m.h.mul_eq] at y
  dsimp only
  rw [← h.mul_assoc,h.mul_comm _ (m.R.emb g.rate),h.mul_assoc,
    Programs.batchRate,Nat.mul_one,← m.R.mul_emb,m.h.mul_eq,h.mul_assoc]
  exact mul_l m.h _ (m.R.trans u y)

theorem batch_band (g : Programs W) (u : Data p d W) (xs : List I)
    (a : m.D) (hp : m.O.le (m.h.size B) (m.O.len p.code))
    (h : ∀ i ∈ xs, Asked B (H i)) :
    Band m a (stop g m xs.length a (m.h.size B)) (batch g u xs H a (m.h.size B)) := by
  induction xs generalizing a with
  | nil =>
    rw [List.length_nil,stop.zero,batch]
    exact Band.empty (m.R.refl _)
  | cons i is ih =>
    rw [batch,List.length_cons,stop.succ]
    apply Band.join _ (ih _ (fun j hj => h j (List.mem_cons_of_mem _ hj)))
    obtain ⟨_,_,_,_,si,sj,li,lj,eq⟩ :=
      (h i (List.mem_cons_self ..)).layout g u a (stop g m 1 a (m.h.size B)) hp
    rw [eq]
    exact Band.group (g.plan ⟨u.names,si.2,sj.2⟩) (add_l m.h a (area g li lj))

theorem batch_read (g : Programs W) (hr : u.Readers Γ) (xs : List I)
    {H : Γ.X → I → Request m → Prop} {a x : Fn Γ}
    (ha : Num m.O Γ a) (hx : Num m.O Γ x)
    (h : ∀ i ∈ xs, Names.Reader m Γ (fun y => H y i)) :
    Dynamic m Γ (fun y => batch g u xs (H y) (a y) (x y)) := by
  induction xs generalizing a with
  | nil =>
    simp only [batch]
    exact Dynamic.one ha ha (WordDef.empty m Γ)
  | cons i is ih =>
    simp only [batch]
    apply Dynamic.join
    · exact issue_read (H := fun y => H y i) g hr ha (stop.num g 1 ha hx) (h i (List.mem_cons_self ..))
    · exact ih (stop.num g 1 ha hx) (fun j hj => h j (List.mem_cons_of_mem _ hj))

theorem batch_run (g : Programs W) (hx : Γ.sat σ x) (hr : u.Readers Γ)
    (hout : Counted m Γ (fun _ => out)) (hc : RuleDef m.O Γ (fun _ => C))
    (xs : List I) (hp : m.O.le (m.h.size B) (m.O.len p.code))
    (h : ∀ i ∈ xs, Asked B (H i))
    (comp : Compacted m N keep tok C out)
    (copy : Copies m N keep tok (batch g u xs H a (m.h.size B)))
    (pref : Pref q out) (st : C a (m.h.size q)) (good : Recast.Good q) :
    ∃ v, Pref v out ∧ C (stop g m xs.length a (m.h.size B)) (m.h.size v) ∧
      Pref q v ∧ Recast.Good v ∧ ∀ i ∈ xs, ∀ r, H i r → Answered u r v := by
  induction xs generalizing a q with
  | nil =>
    rw [List.length_nil,stop.zero]
    exact ⟨q,pref,st,Pref.refl _,good,by simp⟩
  | cons i is ih =>
    rw [batch] at copy
    rw [List.length_cons,stop.succ]
    obtain ⟨v,pv,c,e,gv,first⟩ := issue_run g hx hr hout hc (h i (List.mem_cons_self ..))
      hp comp (Copies.left copy) pref st good
    obtain ⟨w,pw,d,f,gw,last⟩ := ih (fun j hj => h j (List.mem_cons_of_mem _ hj))
      (Copies.right copy) pv c gv
    refine ⟨w,pw,d,?_,gw,?_⟩
    · obtain ⟨r,rfl⟩ := f
      exact e.extend r
    · intro j hj r t
      rcases List.mem_cons.mp hj with rfl|k
      · exact (first r t).extend f
      · exact last j k r t

end
end SIT.Sharp.Recast.Names

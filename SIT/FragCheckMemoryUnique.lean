import SIT.FragCheckMemory

/-! # Functional correctness of the two-track computation -/

namespace SIT.FragCheck.Memory
open FragBuss FragDef FragMask FragTable
variable {m : Model} {Γ : Ctx m.D} {σ : Semantics.Val m.D} {x : Γ.X}

def init (m : Model) : Ctx m.D where
  X := Unit
  next := 0
  sat _ _ := True
  stable := fun _ _ _ _ => trivial

theorem sat (m : Model) : (init m).sat (fun _ => m.O.zero) () := trivial

theorem arg (hx : Γ.sat σ x) (v : m.D) {Q : Prop}
    (k : ∀ {Δ : Ctx m.D} {r : Δ.X → Γ.X}, Ext Δ Γ r →
      ∀ {τ : Semantics.Val m.D} {y : Δ.X}, Δ.sat τ y → Num m.O Δ (fun _ => v) → Q) : Q :=
  k (Γ.addExt v) (Ctx.addSat hx v) (Num.param Γ m.O v)

theorem below (hx : Γ.sat σ x) {t : m.D} (ht : Num m.O Γ (fun _ => t))
    {P : m.D → Prop}
    (hp : ∀ {Δ : Ctx m.D} {r : Δ.X → Γ.X}, Ext Δ Γ r → ∀ {k : Fn Δ},
      Num m.O Δ k → Both m.O Δ (fun y => P (k y)))
    (step : ∀ j, m.R.LT j (m.O.len t) → (∀ k, m.R.LT k j → P k) → P j) :
    ∀ k, m.R.LT k (m.O.len t) → P k := by
  let S (j : m.D) := m.O.le j (m.O.len t) →
    ∀ k, m.O.le k (m.O.len t) → ¬m.O.le j k → P k
  have start : S m.O.zero := fun _ k _ e => (e (m.h.discrete.least _)).elim
  have adv (j) (h : S j) : S (m.O.succ j) := by
    intro l k lk e
    have sj : m.O.succ j = m.R.addFn j (m.R.emb 1) := by rw [m.h.add_eq,m.h.emb_one]; rfl
    have lj : m.R.LT j (m.O.len t) := m.R.lt_of_lt_of_le (m.h.discrete.succ_gt j) l
    have prior (z) (hz : m.R.LT z j) := h (m.R.le_of_lt lj) z
      (m.R.le_of_lt (m.R.lt_trans hz lj)) hz
    rw [sj] at e
    rcases m.R.lt_or_eq_of_le ((m.R.lt_succ_iff _ _).mp e) with lt|rfl
    · exact prior _ lt
    · exact step _ lj prior
  have defS : Sig m.O Γ.push (fun y => S y.2) := by
    have u := ht.lift Γ.ext
    have j := Num.last m.O Γ
    refine ((j.le u.len).imp ?_).yes
    apply u.eachPos (F := fun x k => ¬m.O.le x.2 k → P k)
    intro Δ r e k hk
    exact ((j.lift e).le hk).neg.imp (hp (Γ.ext.comp e) hk)
  intro k hk
  exact FragDef.induct m.h (Nat.le_refl _) hx (F := fun _ => S) defS start adv _
    (m.R.refl _) k (m.R.le_of_lt hk) hk

variable {t p n u v : m.D} {F : Rule m}
abbrev Full (m : Model) (t : m.D) (F : Rule m) (p n : m.D) :=
  Trace m t F (m.O.len t) p n

theorem read_at (h : Full m t F p n) (b : Bool) {j : m.D} (hj : m.R.LT j (m.O.len t)) :
    read m p n b j ↔ F b j (read m p n) := by
  have e := h.2.2 _ (m.R.le_of_lt hj) hj
  cases b
  · exact e.2
  · exact e.1

theorem unique (c : Causal m F) (h : Full m t F p n) (g : Full m t F u v)
    (b : Bool) {j : m.D} (hj : m.R.LT j (m.O.len t)) :
    read m p n b j ↔ read m u v b j := by
  let A (k : m.D) := (bit m.h p k ↔ bit m.h u k) ∧ (bit m.h n k ↔ bit m.h v k)
  have same (k) (a : A k) (b) : read m p n b k ↔ read m u v b k := by
    cases b
    · exact a.2
    · exact a.1
  apply same _ _ b
  apply arg (m := m) (sat m) t
  intro Γ r e σ x hx ht
  apply arg (m := m) hx p
  intro Δ s f τ y hy hp
  apply arg (m := m) hy n
  intro Θ a l ξ z hz hn
  apply arg (m := m) hz u
  intro Υ d k π w hw hu
  apply arg (m := m) hw v
  intro Ξ g' q ν o ho hv
  have w := k.comp q
  have y := l.comp w
  have f' := f.comp y
  refine below ho (ht.lift f') (P := A) ?_ ?_ j hj
  · intro Φ b e' j hj
    have e₁ := (hp.lift (y.comp e')).bit hj m.h (Nat.le_refl _)
    have e₂ := (hu.lift (q.comp e')).bit hj m.h (Nat.le_refl _)
    have e₃ := (hn.lift (w.comp e')).bit hj m.h (Nat.le_refl _)
    have e₄ := (hv.lift e').bit hj m.h (Nat.le_refl _)
    exact (e₁.iff e₂).and (e₃.iff e₄)
  · intro r hr ih
    have both b := (read_at h b hr).trans ((c b r _ _
      (fun b k l => same k (ih k l) b)).trans (read_at g b hr).symm)
    exact ⟨both true,both false⟩

def At (m : Model) (t : m.D) (F : Rule m) (b : Bool) (j : m.D) : Prop :=
  ∃ p, m.O.le p (m.O.succ (m.O.add t t)) ∧
  ∃ n, m.O.le n (m.O.succ (m.O.add t t)) ∧ Full m t F p n ∧ read m p n b j

def ExistsTrace (m : Model) (t : m.D) (F : Rule m) : Prop :=
  ∃ p, m.O.le p (m.O.succ (m.O.add t t)) ∧
  ∃ n, m.O.le n (m.O.succ (m.O.add t t)) ∧ Full m t F p n

theorem at_read (c : Causal m F) (h : Full m t F p n)
    (hp : m.O.le p (m.O.succ (m.O.add t t))) (hn : m.O.le n (m.O.succ (m.O.add t t)))
    (b : Bool) {j : m.D} (hj : m.R.LT j (m.O.len t)) :
    At m t F b j ↔ read m p n b j :=
  ⟨fun ⟨_,_,_,_,g,a⟩ => (unique c g h b hj).mp a,fun a => ⟨p,hp,n,hn,h,a⟩⟩

theorem equation (c : Causal m F) (e : ExistsTrace m t F)
    (b : Bool) {j : m.D} (hj : m.R.LT j (m.O.len t)) :
    At m t F b j ↔ F b j (At m t F) := by
  obtain ⟨p,hp,n,hn,h⟩ := e
  refine (at_read c h hp hn b hj).trans ((read_at h b hj).trans (c _ _ _ _ ?_))
  exact fun b _ l => (at_read c h hp hn b (m.R.lt_trans l hj)).symm

section
variable {w z : Fn Γ} {A : Γ.X → Rule m}

theorem at_def (hf : CanRead m Γ A) (hw : Num m.O Γ w) (hz : Num m.O Γ z)
    (hc : ∀ x, Causal m (A x)) (he : ∀ x, ExistsTrace m (w x) (A x))
    (b : Bool) :
    Both m.O Γ (fun x => At m (w x) (A x) b (z x)) := by
  let B (x : Γ.X) := m.O.succ (m.O.add (w x) (w x))
  have hb : Num m.O Γ B := (hw.add hw).succ
  have sig (f : Prop → Prop) (h : ∀ {Δ : Ctx m.D} {P : Rel Δ},
      Both m.O Δ P → Sig m.O Δ (fun x => f (P x))) :
      Sig m.O Γ (fun x => ∃ p, m.O.le p (B x) ∧ ∃ n, m.O.le n (B x) ∧
        Full m (w x) (A x) p n ∧ f (read m p n b (z x))) := by
    apply hb.bind
    intro Δ r e p hp
    apply (hb.lift e).bind
    intro Θ s d n hn
    have k := e.comp d
    apply (trace_def (m := m) (F := fun x => A (r (s x))) (fun l => hf (k.comp l))
      (hw.lift k) (hw.lift k).len (hp.lift d) hn).yes.and
    apply h
    cases b
    · exact hn.bit (hz.lift k) m.h (Nat.le_refl _)
    · exact (hp.lift d).bit (hz.lift k) m.h (Nat.le_refl _)
  refine ⟨sig id (fun p => p.yes),(sig Not (fun p => p.no)).congr ?_⟩
  intro x
  constructor
  · rintro ⟨_,u,_,v,h,n⟩ a
    by_cases lt : m.R.LT (z x) (m.O.len (w x))
    · exact n ((at_read (hc x) h u v b lt).mp a)
    obtain ⟨p,_,q,_,t,hb⟩ := a
    have le : m.O.le (m.O.len (w x)) (z x) := Classical.byContradiction (fun bad => lt bad)
    cases b
    · exact bit_low m.h (m.R.trans t.2.1 le) hb
    · exact bit_low m.h (m.R.trans t.1 le) hb
  · intro n
    obtain ⟨p,hp,q,hq,h⟩ := he x
    exact ⟨p,hp,q,hq,h,fun a => n ⟨p,hp,q,hq,h,a⟩⟩
end

end SIT.FragCheck.Memory

import SIT.LocalNum
namespace SIT.Local
open Semantics Form

variable {m : Param.Model} {Γ Δ : Ctx m} {p q : Γ.X → Prop} {n k : Γ.X → m.D}

theorem Pred.congr (hp : Pred Γ p) (e : ∀ x, p x ↔ q x) : Pred Γ q :=
  (funext (fun x => propext (e x)) : p = q) ▸ hp

theorem Pred.neg (hp : Pred Γ p) : Pred Γ (fun x => ¬ p x) := by
  obtain ⟨a,w,u,v,t⟩ := hp
  exact ⟨a.neg,w,u,v, fun σ x h => not_congr (t σ x h)⟩

theorem Pred.imp (hp : Pred Γ p) (hq : Pred Γ q) : Pred Γ (fun x => p x → q x) := by
  obtain ⟨a,w,u,v,t⟩ := hp
  obtain ⟨b,w',u',v',t'⟩ := hq
  refine ⟨a.imp b, by simp [bounded,w,w'], by simp [vars,u,u'],fun i hi => ⟨v _ hi,v' _ hi⟩, ?_⟩
  intro σ x h
  rw [Str.sat,t σ x h,t' σ x h]

theorem Pred.and (hp : Pred Γ p) (hq : Pred Γ q) : Pred Γ (fun x => p x ∧ q x) :=
  (hp.imp hq.neg).neg.congr (by intro x; simp)

theorem Pred.or (hp : Pred Γ p) (hq : Pred Γ q) : Pred Γ (fun x => p x ∨ q x) :=
  (hp.neg.imp hq).congr (by intro x; by_cases e : p x <;> simp [e])

theorem Pred.iff (hp : Pred Γ p) (hq : Pred Γ q) : Pred Γ (fun x => p x ↔ q x) :=
  ((hp.imp hq).and (hq.imp hp)).congr (by intro x; exact ⟨fun h => ⟨h.1,h.2⟩,fun h => ⟨h.mp,h.mpr⟩⟩)

theorem Num.lt (hn : Num Γ n) (hk : Num Γ k) :
    Pred Γ (fun x => m.R.LT (n x) (k x)) := (hk.le hn).neg

theorem Num.ne (hn : Num Γ n) (hk : Num Γ k) :
    Pred Γ (fun x => n x ≠ k x) := (hn.eq hk).neg

def Ctx.push (Γ : Ctx m) (i : Nat) : Ctx m where
  X := Γ.X × m.D
  names := i :: Γ.names
  sat σ x := Γ.sat σ x.1 ∧ σ i = x.2
  localize h e := ⟨Γ.localize h.1 (fun j hj => e j (.tail _ hj)), (e i (by simp)).trans h.2⟩

theorem Ctx.extPush (Γ : Ctx m) (i : Nat) : Ext (Γ.push i) Γ Prod.fst :=
  ⟨fun _ h => .tail _ h, fun hx => hx.1⟩

theorem Ctx.numPush (Γ : Ctx m) (i : Nat) (hi : i ≠ 1) :
    Num (Γ.push i) Prod.snd :=
  ⟨i,.head _,hi,fun _ _ h => h.2⟩

theorem Ctx.inj {σ : Val m.D} {x : Γ.X} (h : Γ.sat σ x) {i : Nat}
    (hi : i ∉ Γ.names) (d : m.D) : (Γ.push i).sat (set σ i d) (x,d) :=
  ⟨Γ.localize h (fun j hk => set_other (j := j) (i := i) (fun he => hi (he ▸ hk)) _ _), set_self ..⟩

theorem Pred.ball (hn : Num Γ n) {p : Γ.X → m.D → Prop}
    (hp : ∀ {Δ : Ctx m} {r : Δ.X → Γ.X}, Ext Δ Γ r →
      ∀ {a : Δ.X → m.D}, Num Δ a → Pred Δ (fun x => p (r x) (a x))) :
    Pred Γ (fun x => ∀ i, m.M.le i (n x) → p x i) := by
  obtain ⟨j,hj,hj1,tj⟩ := hn
  let i := DSL.spare (1 :: Γ.names)
  have hi : i ∉ 1 :: Γ.names := DSL.spare_not_mem _
  simp only [List.mem_cons,not_or] at hi
  have hij : i ≠ j := fun e => hi.2 (e.symm ▸ hj)
  obtain ⟨a,w,u,v,t⟩ := hp (Γ.extPush i) (Γ.numPush i hi.1)
  refine ⟨bd i j a, by simp [bounded,hij,w], ?_, ?_, ?_⟩
  · simp [vars,Ne.symm hi.1,Ne.symm hj1,u]
  · intro l hl
    refine ⟨fun e => hl (e.symm ▸ hj),?_⟩
    by_cases he : l = i
    · exact .inl he
    · exact .inr (v _ (by simp [Ctx.push,he,hl]))
  · intro σ x h
    rw [Str.sat]
    apply forall_congr'
    intro d
    rw [set_other hij.symm, tj _ _ h,t _ _ (Ctx.inj h hi.2 d)]

theorem Pred.bex (hn : Num Γ n) {p : Γ.X → m.D → Prop}
    (hp : ∀ {Δ : Ctx m} {r : Δ.X → Γ.X}, Ext Δ Γ r →
      ∀ {a : Δ.X → m.D}, Num Δ a → Pred Δ (fun x => p (r x) (a x))) :
    Pred Γ (fun x => ∃ i, m.M.le i (n x) ∧ p x i) :=
  (Pred.ball hn (p := fun x i => ¬ p x i) (by intro Δ r h a he; exact (hp h he).neg)).neg.congr
    (by intro x; simp)

end SIT.Local

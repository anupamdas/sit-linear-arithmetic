import SIT.Def
namespace SIT.Rep
open Semantics Form

variable {Γ Δ : Ctx} {p q : Γ.X → Prop} {n : Γ.X → Nat}

theorem Pred.congr (hp : Pred Γ p) (e : ∀ x, p x ↔ q x) : Pred Γ q :=
  (funext (fun x => propext (e x)) : p = q) ▸ hp

theorem Pred.neg (hp : Pred Γ p) : Pred Γ (fun x => ¬ p x) := by
  obtain ⟨a,w,v,t⟩ := hp
  exact ⟨a.neg,w,v, fun s σ x h => not_congr (t s σ x h)⟩

theorem Pred.imp (hp : Pred Γ p) (hq : Pred Γ q) : Pred Γ (fun x => p x → q x) := by
  obtain ⟨a,w,v,t⟩ := hp
  obtain ⟨b,w',v',t'⟩ := hq
  refine ⟨a.imp b,⟨w,w'⟩,fun i hi => ⟨v _ hi,v' _ hi⟩, ?_⟩
  intro D M s σ x h
  rw [Str.sat,t s σ x h,t' s σ x h]

theorem Pred.and (hp : Pred Γ p) (hq : Pred Γ q) : Pred Γ (fun x => p x ∧ q x) :=
  (hp.imp hq.neg).neg.congr (by intro x; simp)

theorem Pred.or (hp : Pred Γ p) (hq : Pred Γ q) : Pred Γ (fun x => p x ∨ q x) :=
  (hp.neg.imp hq).congr (by intro x; by_cases e : p x <;> simp [e])

theorem Pred.iff (hp : Pred Γ p) (hq : Pred Γ q) : Pred Γ (fun x => p x ↔ q x) :=
  ((hp.imp hq).and (hq.imp hp)).congr (by intro x; exact ⟨fun h => ⟨h.1,h.2⟩,fun h => ⟨h.mp,h.mpr⟩⟩)

def Ctx.push (Γ : Ctx) (i : Nat) : Ctx where
  X := Γ.X × Nat
  names := i :: Γ.names
  sat s σ x := Γ.sat s σ x.1 ∧ σ i = s.emb x.2
  localize h e := ⟨Γ.localize h.1 (fun j hj => e j (.tail _ hj)), (e i (by simp)).trans h.2⟩

theorem Ctx.extPush (Γ : Ctx) (i : Nat) : Ext (Γ.push i) Γ Prod.fst :=
  ⟨fun _ h => .tail _ h, fun hx => hx.1⟩

theorem Ctx.numPush (Γ : Ctx) (i : Nat) : Num (Γ.push i) Prod.snd := by
  intro j _
  refine ⟨Form.eq j i,True.intro,?_,?_⟩
  · intro k hk
    simp [push] at hk
    simp [Form.eq,Fresh,Atom.vars,hk]
  · intro D M s σ x hx
    change σ j = σ i ↔ _
    rw [hx.2]

theorem Ctx.update {D : Type} {M : Str D} {s : Standard M} {σ : Val D}
    {x : Γ.X} (h : Γ.sat s σ x) {i : Nat} (hi : i ∉ Γ.names) (d : D) :
    Γ.sat s (set σ i d) x :=
  Γ.localize h (fun j hk => set_other (j := j) (i := i) (fun he => hi (he ▸ hk)) _ _)

theorem Ctx.inj {D : Type} {M : Str D} {s : Standard M} {σ : Val D}
    {x : Γ.X} (h : Γ.sat s σ x) {i : Nat} (hi : i ∉ Γ.names) (n : Nat) :
    (Γ.push i).sat s (set σ i (s.emb n)) (x,n) :=
  ⟨Ctx.update h hi _, set_self ..⟩

theorem Num.segment (hn : Num Γ n) {i : Nat} (_hi : i ∉ Γ.names) :
    ∃ a : Fm, a.WF ∧ (∀ k, k ∉ i :: Γ.names → a.Fresh k) ∧
    ∀ {D : Type} {M : Str D} (s : Standard M) (σ : Val D) (x : Γ.X),
      Γ.sat s σ x → (M.sat σ a ↔ ∃ u ≤ n x, σ i = s.emb u) := by
  let j := DSL.spare (i :: Γ.names)
  have hj := DSL.spare_not_mem (i :: Γ.names)
  have hji : j ≠ i := fun e => hj (List.mem_cons.mpr (.inl e))
  have fj : j ∉ Γ.names := fun h => hj (.tail _ h)
  obtain ⟨a,wa,va,ta⟩ := hn j fj
  refine ⟨ex j (conj a (atom (.le i j))), ⟨wa,trivial⟩, ?_, ?_⟩
  · intro k hk
    by_cases he : k = j
    · exact .inl he
    · simp only [List.mem_cons,not_or] at hk
      exact .inr ⟨va k (by simp [he,hk]),by simp [Fresh,Atom.vars,hk,he]⟩
  · intro D M s σ x h
    rw [Str.sat_ex]
    simp only [Str.sat_conj,ta s _ x (Ctx.update h fj _),set_self,Str.sat,Str.atomic,
      set_other hji.symm,exists_eq_left]
    exact ⟨s.small _ _, by rintro ⟨u,hu,e⟩; rw [e]; exact (s.le _ _).mpr hu⟩

theorem Pred.bex (hn : Num Γ n) {p : Γ.X → Nat → Prop}
    (hp : ∀ {Δ : Ctx} {r : Δ.X → Γ.X}, Ext Δ Γ r →
      ∀ {a : Δ.X → Nat}, Num Δ a → Pred Δ (fun x => p (r x) (a x))) :
    Pred Γ (fun x => ∃ i ≤ n x, p x i) := by
  let i := DSL.spare Γ.names
  have hi : i ∉ Γ.names := DSL.spare_not_mem _
  obtain ⟨b,wb,vb,tb⟩ := hn.segment hi
  obtain ⟨a,wa,va,ta⟩ := hp (Γ.extPush i) (Γ.numPush i)
  refine ⟨ex i (conj b a), ⟨wb,wa⟩, ?_, ?_⟩
  · intro j hj
    by_cases e : j = i
    · exact .inl e
    · have h : j ∉ i :: Γ.names := by simp [e,hj]
      exact .inr ⟨vb _ h,va _ h⟩
  · intro D M s σ x h
    rw [Str.sat_ex]
    constructor
    · rintro ⟨d,hd⟩
      obtain ⟨hl,ha⟩ := (M.sat_conj _ _ _).mp hd
      obtain ⟨u,hu,e⟩ := (tb _ _ _ (Ctx.update h hi d)).mp hl
      rw [set_self] at e
      subst d
      exact ⟨u,hu,(ta _ _ _ (Ctx.inj h hi u)).mp ha⟩
    · rintro ⟨u,hu,ha⟩
      exact ⟨_, (M.sat_conj _ _ _).mpr ⟨(tb _ _ _ (Ctx.update h hi _)).mpr ⟨u,hu,set_self ..⟩,
        (ta _ _ _ (Ctx.inj h hi u)).mpr ha⟩⟩

theorem Pred.ball (hn : Num Γ n) {p : Γ.X → Nat → Prop}
    (hp : ∀ {Δ : Ctx} {r : Δ.X → Γ.X}, Ext Δ Γ r →
      ∀ {a : Δ.X → Nat}, Num Δ a → Pred Δ (fun x => p (r x) (a x))) :
    Pred Γ (fun x => ∀ i ≤ n x, p x i) :=
  (Pred.bex (p := fun x i => ¬ p x i) hn (by intro Δ r h a he; exact (hp h he).neg)).neg.congr
    (by intro x; simp)

theorem Num.graph {a : Γ.X → Nat} (hn : Num Γ n) (bound : ∀ x, a x ≤ n x)
    (dec : ∀ {Δ : Ctx} {r : Δ.X → Γ.X}, Ext Δ Γ r →
      ∀ {b : Δ.X → Nat}, Num Δ b → Pred Δ (fun x => b x = a (r x))) :
    Num Γ a := by
  intro i hi
  obtain ⟨m,w,v,t⟩ := hn.segment hi
  obtain ⟨k,wk,vk,tk⟩ := dec (Γ.extPush i) (Γ.numPush i)
  refine ⟨conj m k,⟨w,wk⟩,fun j hj => ⟨v j hj,vk j hj⟩,?_⟩
  intro D M s σ x h
  rw [Str.sat_conj, t s σ x h]
  constructor
  · rintro ⟨⟨u,_,hu⟩,hk⟩
    have he : u = a x := (tk s σ (x,u) ⟨h,hu⟩).mp hk
    exact he ▸ hu
  · intro he
    exact ⟨⟨a x,bound x,he⟩,(tk s σ (x,a x) ⟨h,he⟩).mpr rfl⟩

end SIT.Rep

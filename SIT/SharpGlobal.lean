import SIT.SharpCapacity
import SIT.SharpLaw
import SIT.SharpRec

/-!
# Joining block counts at their shared boundaries

Both readers are relations on the original domain. An endpoint at a
multiple of b is read from the next row with an empty local interval.
-/
namespace SIT.Sharp.Blocks
open FragBuss Semantics FragDef
variable {D : Type} {R : Ops D} {P : D → Prop}
  {C : D → D → D → Prop} {W : D → D → Prop} {z b t j m : D}

structure Local (R : Ops D) (P : D → Prop) (b : D) (C : D → D → D → Prop) : Prop where
  total : ∀ a s, ∃ c, C a s c
  unique : ∀ {a s c d}, C a s c → C a s d → c=d
  bound : ∀ {a s c}, C a s c → R.le c b
  pbound : ∀ {a s c}, C a s c → R.le a s → R.le (R.add a c) s
  empty : ∀ {a c}, C a a c → c=R.zero
  step : ∀ {a s c d}, C a s c → C a (R.succ s) d → R.le a s → ¬R.le (R.add a b) s →
    (P s ∧ d=R.succ c) ∨ (¬P s ∧ d=c)

def Next (R : Ops D) (z b : D) (C : D → D → D → Prop) (j u v : D) :=
  ∃ d, R.le d (R.len z) ∧ C (R.mul j b) (R.mul (R.succ j) b) d ∧ R.add u d=v

structure Table (R : Ops D) (z t b : D) (C : D → D → D → Prop) (W : D → D → Prop) : Prop where
  total : ∀ j, R.le j t → ∃ c, W j c
  unique : ∀ {j c d}, W j c → W j d → c=d
  zero : W R.zero R.zero
  bound : ∀ {j c}, R.le j t → W j c → R.le c (R.mul j b)
  step : ∀ {j c d}, ¬R.le t j → W j c → W (R.succ j) d → Next R z b C j c d

def Read (R : Ops D) (z b : D) (C : D → D → D → Prop) (W : D → D → Prop) (s c : D) :=
  ∃ j, R.le j (R.len z) ∧ R.le (R.mul j b) s ∧ ¬R.le (R.mul (R.succ j) b) s ∧
    ∃ u, R.le u (R.len z) ∧ W j u ∧ ∃ d, R.le d (R.len z) ∧ C (R.mul j b) s d ∧ R.add u d=c

theorem Read.defn {Γ : Ctx D} {Z B : Fn Γ}
    {F : Γ.X → D → D → D → Prop} {V : Γ.X → D → D → Prop}
    (hz : Num R Γ Z) (hb : Num R Γ B)
    (hf : ∀ {Δ : Ctx D} {s : Δ.X → Γ.X}, Ext Δ Γ s → ∀ {a i c : Fn Δ},
      Num R Δ a → Num R Δ i → Num R Δ c → Pred R Δ (fun x => F (s x) (a x) (i x) (c x)))
    (hv : RuleDef R Γ V) :
    RuleDef R Γ (fun x => Read R (Z x) (B x) (F x) (V x)) := by
  intro Δ s e i c hi hc
  unfold Read
  apply (hz.lift e).sharpEx
  intro Θ r f j hj
  have eb := hb.lift (e.comp f)
  apply ((hj.mul eb).leS (hi.lift f)).and
  apply ((hj.succ.mul eb).leS (hi.lift f)).neg.and
  apply (hz.lift (e.comp f)).sharpEx
  intro Ξ q g u hu
  apply (hv ((e.comp f).comp g) (hj.lift g) hu).and
  apply (hz.lift ((e.comp f).comp g)).sharpEx
  intro Ω p h d hd
  exact (hf (((e.comp f).comp g).comp h) ((hj.mul eb).lift (g.comp h))
    (hi.lift ((f.comp g).comp h)) hd).and (((hu.lift h).add hd).eqS (hc.lift ((f.comp g).comp h)))

variable (H : R.Models 0) (h : Local R P b C)
include H h

theorem advance (size : R.le b (R.len z)) (ht : R.le (R.mul t b) (R.len z))
    (j u : D) (lt : ¬R.le t j) (hu : R.le u (R.mul j b)) :
    ∃ v, R.le v (R.len z) ∧ Next R z b C j u v ∧ R.le v (R.mul (R.succ j) b) ∧
      ∀ e, R.le e (R.len z) → Next R z b C j u e → e=v := by
  obtain ⟨d,hd⟩ := h.total (R.mul j b) (R.mul (R.succ j) b)
  have bd : R.le (R.add u d) (R.mul (R.succ j) b) := by
    rw [succ_mul H]
    exact H.discrete.trans (add_r H hu _) (add_l H _ (h.bound hd))
  refine ⟨_,H.discrete.trans bd (H.discrete.trans
    (H.discrete.mul_mono _ (H.discrete.discrete lt)) ht),
    ⟨_,H.discrete.trans (h.bound hd) size,hd,rfl⟩,bd,?_⟩
  rintro e _ ⟨v,_,hv,rfl⟩
  rw [h.unique hv hd]

variable (w : Table R z t b C W)
include w

theorem unique {s c d : D} (a : Read R z b C W s c) (a' : Read R z b C W s d) : c=d := by
  obtain ⟨i,_,lo,hi,u,_,hu,k,_,hk,rfl⟩ := a
  obtain ⟨j,_,lj,hj,v,_,hv,l,_,hl,rfl⟩ := a'
  have eq := H.discrete.antisymm (div_mono H lo hj (H.discrete.refl _))
    (div_mono H lj hi (H.discrete.refl _))
  subst j
  rw [w.unique hu hv,h.unique hk hl]

theorem law (hb : R.le R.one b) (size : R.le b (R.len z)) (hm : R.le m (R.len z))
    (hi : ¬ R.le (R.mul (R.succ t) b) m) :
    PrefixLaw R m P (Read R z b C W) := by
  have total (s : D) (hs : R.le s m) : ∃ c, Read R z b C W s c := by
    have le := H.discrete.trans hs hm
    obtain ⟨j,lo,up⟩ := div_exists H hb le
    have jt := div_mono H lo hi hs
    obtain ⟨u,hu⟩ := w.total _ jt
    obtain ⟨d,hd⟩ := h.total (R.mul j b) s
    exact ⟨_,j,H.discrete.trans (div_bound H hb lo) le,lo,up,u,
      H.discrete.trans (w.bound jt hu) (H.discrete.trans lo le),hu,d,
      H.discrete.trans (h.bound hd) size,hd,rfl⟩
  have bound {s c : D} (hs : R.le s m) (a : Read R z b C W s c) : R.le c s := by
    obtain ⟨j,_,lo,_,u,_,hu,d,_,hd,rfl⟩ := a
    exact H.discrete.trans (add_r H (w.bound (div_mono H lo hi hs) hu) _) (h.pbound hd lo)
  obtain ⟨o,ho⟩ := total _ (H.discrete.least _)
  have eo := H.discrete.antisymm (bound (H.discrete.least _) ho) (H.discrete.least _)
  refine ⟨total,fun {_ _ _} _ => unique H h w,bound,eo ▸ ho,?_⟩
  intro s c d ls a a'
  obtain ⟨j,_,lo,up,u,_,hu,k,_,hk,rfl⟩ := a
  obtain ⟨i,_,li,ui,v,_,hv,l,_,hl,rfl⟩ := a'
  have ss := H.discrete.discrete ls
  have jj := div_mono H lo ui (le_add H _ _)
  obtain ⟨d,hd⟩ := h.total (R.mul j b) (R.succ s)
  have eq : R.add v l = R.add u d := by
    by_cases endp : R.le (R.mul (R.succ j) b) (R.succ s)
    · have ep := H.discrete.antisymm endp (H.discrete.discrete up)
      have ub : ¬R.le (R.mul (R.succ (R.succ j)) b) (R.succ s) := by
        rw [succ_mul H (R.succ j),ep]
        exact succ_not_le H (add_l H _ hb)
      have ei := H.discrete.antisymm (div_mono H li ub (H.discrete.refl _))
        (div_mono H endp ui (H.discrete.refl _))
      subst i
      have lt := succ_not_le H (div_mono H endp hi ss)
      obtain ⟨k',_,hk',e⟩ := w.step lt hu hv
      rw [ep] at hl hk'
      rw [h.empty hl,H.discrete.add_zero,← e,h.unique hk' hd]
    · have ei := H.discrete.antisymm (div_mono H li endp (H.discrete.refl _)) jj
      subst i
      rw [w.unique hv hu,h.unique hl hd]
  rw [eq]
  rw [succ_mul H] at up
  rcases h.step hk hd lo up with ⟨p,rfl⟩ | ⟨p,rfl⟩
  · exact .inl ⟨p,(H.discrete.add_assoc ..).symm⟩
  · exact .inr ⟨p,rfl⟩
end SIT.Sharp.Blocks

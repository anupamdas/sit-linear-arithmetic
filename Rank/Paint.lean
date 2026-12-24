import Rank.Field

/-!
# Constructing disjoint fields from sharp requests
-/

namespace Rank.Engine

open SIT SIT.FragBuss SIT.FragDef SIT.Semantics Blocks.Parser
noncomputable section
variable {m : Engine} {n cap w : m.X} {G : m.X → m.X → Prop}


/-- A request is an address and the value to store there.
Multiple requests may specify the same field. -/
structure Fields (n cap w : m.X) (G : m.X → m.X → Prop) : Prop where
  scan : m.Scan (fun a : m.X × m.X => G a.1 a.2)
  fits : ∀ i x, G i x → i+w ≤ n ∧ x ≤ cap ∧ m.R.len x ≤ w
  separate : ∀ i x j y, G i x → G j y → i+w ≤ j ∨ j+w ≤ i ∨ (i = j ∧ x = y)

theorem Fields.store (g : Fields n cap w G) (u : m.Upper)
    (sn : Small n) (sc : Small cap) :
    ∃ t, m.R.len t ≤ n ∧
      (∀ i x, G i x → Slice t i w x) ∧
      ∀ b, Sharp.Bit m.R t b → ∃ i x, G i x ∧ i ≤ b ∧ b < i+w := by
  let f (b : m.X) := ∃ i, i ≤ n ∧ ∃ x, x ≤ cap ∧ G i x ∧
    ∃ k, k ≤ n ∧ i+k = b ∧ k < w ∧ Sharp.Bit m.R x k
  have d : m.Scan f := by
    unfold f
    apply sn.ex
    apply sc.ex
    apply Scan.and
    · apply g.scan.pair <;> scanning
    · apply sn.ex
      scanning
  obtain ⟨t,l,r⟩ := d.comp u sn
  refine ⟨t,l,?_,?_⟩
  · intro i x h
    obtain ⟨a,b,c⟩ := g.fits i x h
    refine ⟨c,fun k hk => ?_⟩
    rw [r _ (by counting)]
    constructor
    · rintro ⟨j,_,y,_,q,k',_,e,f',s⟩
      rcases g.separate _ _ _ _ h q with z|z|⟨rfl,rfl⟩
      · exfalso; counting [nn k']
      · exfalso; counting [nn k]
      · exact (add_left_cancel e : k'=k) ▸ s
    · exact fun s => ⟨i,le_self_add.trans a,x,b,h,k,hk.le.trans (le_add_self.trans a),rfl,hk,s⟩
  · intro b h
    obtain ⟨i,_,x,_,q,k,_,rfl,e,_⟩ := (r b ((bit_limit h).trans_le l)).mp h
    exact ⟨i,x,q,le_self_add,by gcongr⟩

theorem disjoint_product {a b w : m.X} (e : a ≠ b) :
    w*a+w ≤ w*b ∨ w*b+w ≤ w*a := by
  rcases lt_or_gt_of_ne e with h|h
  · left; simpa only [mul_add,mul_one] using mul_le_mul_of_nonneg_left (step h) (nn w)
  · right; simpa only [mul_add,mul_one] using mul_le_mul_of_nonneg_left (step h) (nn w)


end
end Rank.Engine


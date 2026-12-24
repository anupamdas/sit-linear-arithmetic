import Rank.TwinLists
import Rank.WholeModest
/-! # One sparse model realizes both sets of finite requirements -/
namespace Rank.Joint

open SIT SIT.Semantics SIT.Form Blocks Blocks.Parser
open Rank.Gap Rank.Gap.Check
open Rank.Segmented (D)
noncomputable section

open Engine Warp Print

theorem simultaneous {X Y : Fm → Prop} (d : Admissible X Y) : matchFinite X Y := by
  intro ps gs fs p g f avoid
  obtain ⟨m,wide,s,_,⟨w,h,z⟩,negD,negF⟩ :=
    twice d.closed ps fs gs p f (fun a l e => g _ l (d.thm a e))
  obtain ⟨K,field,order,ring',⟨b⟩⟩ := carrier_exists m
  let V := b.face
  obtain ⟨J,c,issued⟩ := V.supply z ps
  have t := c.setting
  let G := t.grid ps
  have o : V.NoShort ps fs (V.val (m.R.len (size w))) := by
    intro a u v l small
    obtain ⟨k,q⟩ := modest_bound V h small
    exact negD k a u v l q
  refine ⟨_,inferInstance,(V.domain G).ops.graphs,V.printed_model G,?_,?_,?_⟩
  · intro a u
    obtain ⟨v,q⟩ := issued a u
    exact t.admit_flat q u
  · intro a u σ r
    rcases V.flat_modest (t.atlas ps) (c.zone ps) (B := a) (σ := σ) r with k|⟨v,l,small⟩
    · exact avoid a k u
    obtain ⟨k,q⟩ := modest_bound V h small
    exact negF k a u v (Print.from_nil l) q
  intro a u
  exact V.refuse (t.atlas ps) (c.zone ps) o a u (fun l => f a u (p a l))

theorem finite_pair {X Y : Fm → Prop} (d : Admissible X Y) : FinitePair X Y :=
  extend d (simultaneous d)

end
end Rank.Joint


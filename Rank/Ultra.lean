import Rank.UltraRel
import Rank.ReplayAll

/-! A wide model satisfying the full true arithmetic theory of the standard
structure. The identity sequence gives a nonstandard parameter. -/

namespace Rank.Ultra
open SIT SIT.Semantics Engine
noncomputable section

def model := Engine.ofSharp world
def embed (f : ℕ → ℕ) : model.X := el f
def view (x : model.X) : ℕ → ℕ := rep x
theorem embed_view (x : model.X) : embed (view x) = x := el_rep _
theorem embed_eq {f g : ℕ → ℕ} : embed f = embed g ↔ Often (fun i => f i = g i) := el_eq

theorem los (a : Fm) (σ : ℕ → Val ℕ) :
    model.R.graphs.sat (fun j => embed (fun i => σ i j)) a ↔
      Often (fun i => FragBuss.standard.graphs.sat (σ i) a) := by
  change world.M.sat (lift σ) a ↔ _
  rw [graphs]
  exact los_rel _ _

theorem standard (a : Fm) (h : FragBuss.standard.graphs.Valid a) :
    model.R.graphs.Valid a := by
  change world.M.Valid a
  rw [graphs]
  exact valid _ h

theorem embed_add (f g : ℕ → ℕ) :
    embed f + embed g = embed (fun i => f i + g i) := by
  change world.M.add (el f) (el g) (el _)
  rw [graphs]
  exact (three FragBuss.standard.graphs.add _ _ _).mpr (Often.all fun _ => rfl)

theorem embed_mul (f g : ℕ → ℕ) :
    embed f * embed g = embed (fun i => f i * g i) := by
  change world.M.mul (el f) (el g) (el _)
  rw [graphs]
  exact (three FragBuss.standard.graphs.mul _ _ _).mpr (Often.all fun _ => rfl)

theorem embed_cast (n : ℕ) : embed (fun _ => n) = (n:model.X) := by
  induction n with
  | zero =>
    rw [Nat.cast_zero]
    change world.M.zero (el (fun _ => 0))
    rw [graphs]
    exact (one FragBuss.standard.graphs.zero _).mpr (Often.all fun _ => rfl)
  | succ n ih =>
    rw [Nat.cast_succ,← ih]
    symm
    change world.M.succ (el (fun _ => n)) (el (fun _ => n+1))
    rw [graphs]
    exact (two FragBuss.standard.graphs.succ _ _).mpr (Often.all fun _ => rfl)

theorem embed_le {f g : ℕ → ℕ} :
    embed f ≤ embed g ↔ Often (fun i => f i ≤ g i) := by
  change world.M.le (el f) (el g) ↔ _
  rw [graphs]
  exact two FragBuss.standard.graphs.le _ _

theorem embed_lt {f g : ℕ → ℕ} :
    embed f < embed g ↔ Often (fun i => f i < g i) := by
  rw [← not_le,embed_le,← Often.not_iff]
  simp only [not_le]

theorem embed_len (f : ℕ → ℕ) :
    model.R.len (embed f) = embed (fun i => FragBuss.standard.len (f i)) := by
  let σ : ℕ → Val ℕ := fun i j => if j = 2 then f i else FragBuss.standard.len (f i)
  apply (world.hl (fun j => embed (fun i => σ i j))).mp
  apply (los _ σ).mpr
  exact Often.all (fun i => ((Sharp.World.ofModels (FragBuss.standard_models 0)).hl (σ i)).mpr rfl)

theorem std_length (n : ℕ) : n ≤ FragBuss.standard.len (2 ^ n) := by
  by_contra b
  exact (Nat.lt_irrefl _) ((FragBuss.standard_length_cut (2 ^ n) n).mp (le_of_not_ge b))

instance wide : Engine.Wide model where
  upper := world.h
  short x := by
    refine ⟨embed (fun i => 2 ^ view x i),?_⟩
    rw [embed_len]
    exact (embed_view x).symm.le.trans (embed_le.mpr (Often.all (fun i => std_length (view x i))) :
      embed (view x) ≤ embed (fun i => FragBuss.standard.len (2 ^ view x i)))

def s := embed id
theorem large : Warp.Large s := by
  intro n
  rw [← embed_cast]
  exact embed_lt.mpr (Often.tail (n+1) (fun _ h => h))

private theorem excludes (a : Fm) (h : FragBuss.standard.graphs.Valid (.neg a))
    (σ : Val world.D) : ¬world.M.sat σ a := standard _ h σ

private theorem no_refute {t : SIT.Graph.Test} (h : Blocks.Correct (Blocks.B t))
    (d : SIT.Sharp.Recast.Direct t) :
    ¬Sharp.Recast.Ordinary.Proves world (world.R.word (Words.word Form.bot)) := by
  intro e
  have t := excludes (Blocks.B _ Form.bot) h.con (fun _ => (0:model.X))
  exact t ((d.sat world Form.bot (fun _ => (0:model.X))).mpr e)

private theorem to_ordinary (w : Warp.T model) (e : Print.refutes w) :
    Sharp.Recast.Ordinary.Proves world (world.R.word (Words.word Form.bot)) := ⟨w,e⟩

theorem clean (w : Warp.T model) : ¬Print.refutes w := fun e =>
  no_refute (t := Blocks.Parser.printed .pind) Print.correct Print.direct (to_ordinary w e)

end
end Rank.Ultra

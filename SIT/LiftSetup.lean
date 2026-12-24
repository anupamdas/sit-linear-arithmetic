import SIT.LiftGraph
import SIT.OrdinaryLaws
import SIT.CreditTable

/-!
# Replay directly from the first-pass table and the local templates

The context names the source, seed and table, a bound for the replay,
the corresponding parser budget and the fixed numerals. The lift reads
the stored body and prints the ordinary word for its star. The table,
proofs and entries may all have nonstandard lengths.
-/

namespace SIT.OrdinaryH
open Semantics Words Scan UniformB
open Param (Model Ctx Ext WFun Fun)
open SIT.WordReplay
open Scan.Grammar (counts)

namespace ReplayInput

def ctx : Ctx where
  X m := m.D × m.R.Word × m.R.Word × m.R.Word
  names := [22,23,24,25,26,27] ++ (capped scanLimit).names
  sat m σ x := (capped scanLimit).sat m σ (x.1,x.1) ∧
    σ 22 = x.2.1.scale ∧ σ 23 = x.2.1.raw ∧
    σ 24 = x.2.2.1.scale ∧ σ 25 = x.2.2.1.raw ∧
    σ 26 = x.2.2.2.scale ∧ σ 27 = x.2.2.2.raw
  localize h e :=
    ⟨(capped scanLimit).localize h.1 (fun i hi => e i (List.mem_append_right _ hi)),
      (e 22 (by decide)).trans h.2.1,(e 23 (by decide)).trans h.2.2.1,
      (e 24 (by decide)).trans h.2.2.2.1,(e 25 (by decide)).trans h.2.2.2.2.1,
      (e 26 (by decide)).trans h.2.2.2.2.2.1,(e 27 (by decide)).trans h.2.2.2.2.2.2⟩

theorem extend : Ext ctx (capped scanLimit) (fun _ x => (x.1,x.1)) :=
  ⟨fun _ hi => List.mem_append_right _ hi,fun h => h.1⟩

theorem k : Constants ctx := (capped.k scanLimit).lift extend

theorem source : WNum ctx (fun _ x => x.2.1) :=
  ⟨⟨22,by decide,by decide,fun _ _ _ h => h.2.1⟩,
   ⟨23,by decide,by decide,fun _ _ _ h => h.2.2.1⟩⟩

theorem seed : WNum ctx (fun _ x => x.2.2.1) :=
  ⟨⟨24,by decide,by decide,fun _ _ _ h => h.2.2.2.1⟩,
   ⟨25,by decide,by decide,fun _ _ _ h => h.2.2.2.2.1⟩⟩

theorem table : WNum ctx (fun _ x => x.2.2.2) :=
  ⟨⟨26,by decide,by decide,fun _ _ _ h => h.2.2.2.2.2.1⟩,
   ⟨27,by decide,by decide,fun _ _ _ h => h.2.2.2.2.2.2⟩⟩

theorem bound : Num ctx (fun _ x => x.1) := (capped.second scanLimit).lift extend

theorem within : Within ctx labels (fun _ x => x.1) :=
  ((TreeTest.bounded (f := counts.form) counts.form_def).within (capped.second scanLimit)
    (capped.impTag _) (capped.allTag _)).lift extend

def vals (m : Model) (n : m.D) (p q t : m.R.Word) (i : Nat) : m.D :=
  if 4 ≤ i ∧ i < 21 then m.R.emb (i-4) else
  match i with
  | 21 => scanLimit m n
  | 22 => p.scale
  | 23 => p.raw
  | 24 => q.scale
  | 25 => q.raw
  | 26 => t.scale
  | 27 => t.raw
  | _ => n

theorem sat (m : Model) (n : m.D) (p q t : m.R.Word) :
    ctx.sat m (vals m n p q t) (n,p,q,t) := by
  refine ⟨⟨⟨rfl,rfl,?_⟩,rfl⟩,rfl,rfl,rfl,rfl,rfl,rfl⟩
  intro i hi
  rw [vals,if_pos (by omega),Nat.add_sub_cancel_left] <;> omega

end ReplayInput

variable {m : Model} {p q t a b : m.R.Word} {C D : Nat} {E A : Fm}

theorem prepare (qGood : Good (labels m) q)
    (qBound : m.M.le q.scale (power m (factor p) D))
    (keys : (m.R.stream m.ind).uniqueKeys t)
    (hit : (m.R.stream m.ind).lookup t (m.R.word (word A)) (m.R.word (word E)))
    (library : Templates (labels m) (tableLift checker t) C p q) :
    Nonempty (Setup labels C D A (star checker E) m p) :=
  ⟨{ Γ := ReplayInput.ctx
     src := fun _ x => x.2.1
     seed := fun _ x => x.2.2.1
     bound := fun _ x => x.1
     liftLine := fun _ x => tableLift checker x.2.2.2
     labelDef := ReplayInput.within
     lineDef := tableLift_def checker ReplayInput.k ReplayInput.table
     srcDef := ReplayInput.source
     seedDef := ReplayInput.seed
     boundDef := ReplayInput.bound
     free := by decide
     σ := ReplayInput.vals m (limit (C+C) q p) p q t
     x := (limit (C+C) q p,p,q,t)
     sat := ReplayInput.sat _ _ _ _ _
     input := rfl
     initial := qGood
     seedCost := qBound
     budget := m.R.refl _
     library := library
     finalLine := tableLift_standard _ _ keys hit }⟩

theorem liftWord_form (hb : counts.form m b) : counts.form m (liftWord checker b) := by
  have ha := counts.form_all (Semantics.RingOps.Word.var_name m.ind m.R 0)
    (counts.form_imp hb (counts.form_word (provAt checker)))
  unfold liftWord
  rw [show m.R.word [.all,.v,.imp] =
    m.R.word [.all] ⋄ m.R.word (varWord 0) ⋄ m.R.word [.imp] by
      exact (m.R.word_append m.ind [.all] [.v,.imp]).trans
        (congrArg ((m.R.stream m.ind).cat _) (m.R.word_append m.ind [.v] [.imp]))]
  rw [assoc,assoc]
  exact ha

theorem tableLift_form (keys : (m.R.stream m.ind).uniqueKeys t)
    (hit : (m.R.stream m.ind).lookup t a b) (hb : counts.form m b)
    (hcost : m.M.le b.scale (power m (ModelMark.weight m a) C)) :
    let u := tableLift checker t a
    (labels m).form u ∧ (m.R.stream m.ind).clean u ∧ m.M.le (ModelMark.weight m u)
      (power m (ModelMark.weight m a) (C + overhead checker)) := by
  intro u
  have hu : u = liftWord checker b := tableLift_hit checker keys hit
  rw [hu]
  have h := liftWord_form hb
  exact ⟨h,h.1.1.clean,liftWord_cost checker hcost⟩

/-- These are precisely the three local extensions needed after
    lookup. Earlier certificate lines are available through Pref q. -/
structure Blocks (C : Nat) (p q t : m.R.Word) : Prop where
  ax : ∀ a u, (m.R.stream m.ind).member p a → (labels m).ax a → Pref q u → Good (labels m) u →
    Emits (labels m) C u a (tableLift checker t a)
  gen : ∀ a u v b, (m.R.stream m.ind).member p a → (labels m).name v →
    (m.R.stream m.ind).member p b → a = (labels m).allTag ⋄ v ⋄ b →
    Pref q u → Good (labels m) u →
    (m.R.stream m.ind).member u (tableLift checker t b) →
    Emits (labels m) C u a (tableLift checker t a)
  attach : ∀ u a b, (m.R.stream m.ind).member p (arrow (labels m) a b) →
    (m.R.stream m.ind).member p a → (m.R.stream m.ind).member p b →
    Pref q u → Good (labels m) u →
    (m.R.stream m.ind).member u (tableLift checker t (arrow (labels m) a b)) →
    Emits (labels m) C u (arrow (labels m) a b)
      (arrow (labels m) (tableLift checker t a) (tableLift checker t b))

theorem Blocks.templates (h : Blocks (C+overhead checker) p q t)
    (src : Good (labels m) p) (keys : (m.R.stream m.ind).uniqueKeys t)
    (entry : ∀ a, (m.R.stream m.ind).member p a →
      ∃ b, (m.R.stream m.ind).lookup t a b ∧ counts.form m b ∧
        m.M.le b.scale (power m (ModelMark.weight m a) C)) :
    Templates (labels m) (tableLift checker t) (C+overhead checker) p q where
  form a ha := by
    obtain ⟨b,hit,hb,hcost⟩ := entry a ha
    exact tableLift_form keys hit hb hcost
  split a b c d ha hc e := by
    obtain ⟨r,hr⟩ := ha
    obtain ⟨s,hs⟩ := hc
    have f : counts.form m a := (src.2 r a hr).1
    exact f.prefix (src.2 s c hs).1 e
  ax := h.ax
  gen := h.gen
  attach := h.attach

end SIT.OrdinaryH

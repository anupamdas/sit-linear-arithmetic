import Rank.BinaryVac

/-!
# Singleton certificates and binary successor templates
-/

namespace Rank.Gap

open SIT SIT.FragBuss SIT.FragDef SIT.Semantics SIT.Words Blocks.Parser Blocks.Plain Rank.Engine Rank.Print Rank.Warp
open scoped SIT.Sharp
noncomputable section
variable {m : Engine} [Engine.Wide m] {s n i j k x y z u v a b d : m.X} {w p q r t : T m} {P Q : Type} {f : P → T m} {A B : Form P}


open Form Sharp.Recast

def Ident {D : Type} (U : D → Prop) (z : D) := ∀ y, U y ↔ y=z

def point (g : ℕ → Form P) :=
  conj (ex 0 (g 0)) (all 0 (all 1 (imp (g 0) (imp (g 1) (Form.eq 0 1)))))

def out (d : Outside) (b : Bool) (x : d.D) :=
  if b then d.O.succ (d.O.add x x) else d.O.add x x

def pushed (b : Bool) (i : P) := (fol P).atVar 0 (attach b i)

variable {D : Type} {d' : Outside} {U : P → D → Prop} {σ : Val D} {M : Str D} {g : ℕ → Form P}

omit [Engine.Wide m] in
theorem point_wf (u : ∀ x, (g x).WF) : (point g).WF := ⟨u _,u _,u _,trivial⟩

omit [Engine.Wide m] in
theorem point_sat (M : Str D) (U : P → D → Prop) (σ : Val D) (a : D → Prop)
    (e : ∀ ρ i, Aux.sat M U ρ (g i) ↔ a (ρ i)) :
    Aux.sat M U σ (point g) ↔ ∃ z, Ident a z := by
  simp only [point,Aux.sat_conj,Aux.sat_ex,Aux.sat,e,Form.eq,Str.atomic,set_self,set_other
    (by decide : 0 ≠ 1)]
  constructor
  · rintro ⟨⟨z,t⟩,l⟩
    exact ⟨z,fun y => ⟨fun h => l _ _ h t,fun h => h.symm ▸ t⟩⟩
  rintro ⟨z,l⟩
  exact ⟨⟨z,(l _).mpr rfl⟩,fun x y h k => ((l _).mp h).trans ((l _).mp k).symm⟩

omit [Engine.Wide m] in
theorem hole_sat (M : Str D) (U : P → D → Prop) (σ : Val D) (i : P) :
    Aux.sat M U σ (point (hole i)) ↔ ∃ z, Ident (U i) z :=
  point_sat M U σ (U i) (fun _ _ => Iff.rfl)

omit [Engine.Wide m] in
theorem dbl_sat (e : Outside) (b : Bool) (σ : Val e.D) :
    e.M.sat σ (dbl b) ↔ out e b (σ 1) = σ 0 := by
  cases b with
  | false => rfl
  | true =>
    simp only [dbl,Str.sat_ex,Str.sat_conj,Str.sat,Str.atomic,set_self,
      set_other (by decide : 0 ≠ 2),set_other (by decide : 1 ≠ 2)]
    change (∃ z, e.O.add (σ 1) (σ 1)=z ∧ e.O.succ z = σ 0) ↔ _
    rw [exists_eq_left']
    rfl

omit [Engine.Wide m] in
theorem attach_sat (d : Outside) (U : P → d.D → Prop) (b : Bool) (i : P)
    (σ : Val d.D) {x : d.D} (p : Ident (U i) x) :
    Aux.sat d.M U σ (attach b i) ↔ σ 0 = out d b x := by
  unfold Ident at p
  simp only [attach,Aux.sat_ex,Aux.sat_conj,Aux.sat_embed,Aux.sat,dbl_sat,p,
    set_self,set_other (by decide : 0 ≠ 1)]
  rw [exists_eq_right,eq_comm]

omit [Engine.Wide m] in
theorem pushed_sat (d : Outside) (U : P → d.D → Prop) (b : Bool) (i : P)
    {x : d.D} (p : Ident (U i) x) (σ : Val d.D) (j : ℕ) :
    Aux.sat d.M U σ (pushed b i j) ↔ σ j = out d b x := by
  unfold pushed Logic.atVar
  split
  · next e => rw [e]; exact attach_sat _ _ _ _ _ p
  · next e => simp [fol,Aux.sat,Str.atomic,Form.eq,e,attach_sat _ _ _ _ _ p]

omit [Engine.Wide m] in
theorem pushed_wf (b : Bool) (i : P) (j : ℕ) : (pushed b i j).WF := by
  unfold pushed Logic.atVar
  split
  · exact attach_wf ..
  exact ⟨trivial,attach_wf ..⟩


end
end Rank.Gap


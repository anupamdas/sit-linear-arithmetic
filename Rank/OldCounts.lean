import Rank.Binders

/-!
# The new interval counts agree with the original compressed census
-/

namespace Rank.Print

open SIT SIT.FragBuss SIT.FragDef SIT.Semantics SIT.Words Blocks.Parser Blocks.Plain Rank.Engine
open scoped SIT.Sharp
noncomputable section
variable {m : Engine} {h : m.Upper} {w v x y z a b p : Text h} {i j k d n : m.X} {s u t : m.Pos} {r : m.Page} {c : Channel}


open Sharp.Grammar

def digits : Channel → List Tok
  | .branch => atLeastTwo
  | .extra => three
  | .leaf => leaf
  | .line => [.sep]

abbrev volume (c : Channel) (x : Text h) : m.X :=
  tallies.tally (digits c) (W h) x

theorem occurs (c : Channel) (d : m.X) :
    m.lang.occurs c d ↔ ∃ t ∈ digits c, d = (digit t : m.X) := by
  cases c <;> simp only [Language.occurs,anyL,leq,num,digits,atLeastTwo,three,leaf,
    List.mem_cons,List.not_mem_nil,or_and_right,exists_or,exists_eq_left,false_and,exists_false,or_false,digit]

theorem hit (a : At w s x) (e : r.p = w.code) (b : r.b+i = s.start)
    (l : j < size x) :
    Hit r c (i+j) ↔ Sharp.Letters (digits c) (W h) x.raw j := by
  unfold Hit Sharp.Letters
  rw [e,← add_assoc,b]
  constructor
  · rintro ⟨v,_,g,y⟩
    obtain ⟨t,p,rfl⟩ := (occurs ..).mp y
    exact ⟨t,p,by rw [emb]; exact (a.raw l _).mp g⟩
  · rintro ⟨t,p,g⟩
    have d : (digit t:m.X) ≤ 13 := by
      have q := ((W h).R.le (digit t) 13).mpr (Nat.le_of_lt_succ (digit_lt t))
      rw [emb,emb,Nat.cast_ofNat] at q
      exact q
    rw [emb] at g
    exact ⟨_,d,(a.raw l _).mpr g,(occurs ..).mpr ⟨t,p,rfl⟩⟩

theorem attach {Γ : Ctx m.X} {σ : Val m.X} {x : Γ.X}
    (z : Γ.sat σ x) (s : List m.X) :
    ∃ (Δ : Ctx m.X) (f : Δ.X → Γ.X) (y : Δ.X) (τ : Val m.X),
      Ext Δ Γ f ∧ Δ.sat τ y ∧ f y=x ∧ m.Contains Δ s := by
  induction s with
  | nil => exact ⟨Γ,id,x,σ,⟨le_refl _,fun t => t⟩,z,rfl,by simp [Contains]⟩
  | cons a s ih =>
    obtain ⟨Δ,f,y,τ,g,k,e,d⟩ := ih
    refine ⟨_,_,_,_,g.comp (Δ.addExt a),Ctx.addSat k a,e,?_⟩
    intro v l
    rcases List.mem_cons.mp l with rfl|p
    · exact Num.param Δ m.R _
    · exact (d _ p).lift (Δ.addExt a)

theorem hosted {F : m.X → m.X → Prop} (d : m.Scan (fun a : m.X × m.X => F a.1 a.2)) :
    Sharp.Census.Hosted m.R F := by
  obtain ⟨s,b⟩ := d
  intro Γ σ x z
  obtain ⟨Δ,f,y,τ,g,k,e,c⟩ := attach z s
  refine ⟨Δ,f,y,τ,fun _ => F,g,k,e,?_,rfl⟩
  intro U l ext i v hi hv
  exact b U (fun r => (i r,v r)) (c.map ext) ⟨hi,hv⟩

theorem ledger_prefix (L : Book r c) : Sharp.PrefixLaw m.R r.m (Hit r c)
    (fun i v => L.f i = v) := by
  refine ⟨fun _ _ => ⟨_,rfl⟩,fun _ a b => a.symm.trans b,?_,L.init,?_⟩
  · rintro i _ l rfl
    obtain ⟨v,d,b⟩ := L.diff (nn i) l
    unfold Ledger.Delta at d
    rw [L.init] at d
    rw [← d]
    exact b
  · rintro i _ _ l rfl rfl
    exact L.step i l

theorem delta_volume (L : Book r c) (a : At w s x) (e : r.p = w.code)
    (b : r.b+i = s.start) (f : r.b+j = s.stop) (l : j ≤ r.m) :
    L.Delta i j (volume c x) := by
  have g : i + size x = j := by counting [a.end_eq]
  obtain ⟨B,bH,law,bn⟩ := (Sharp.letters_test (digits c)).law x.raw (Sharp.size_bound x)
  have ha : Sharp.Census.Hosted m.R (fun i v => L.f i = v) :=
    hosted (F := fun i v => L.f i = v) L.scan
  have sz : m.R.le (m.R.add i (size x)) r.m := by
    change i+size x ≤ r.m
    rw [g]
    exact l
  exact (Sharp.Census.shift (W h).h ha bH (ledger_prefix L) law rfl sz
    (Sharp.size_bound x) (fun t q => hit a e b q) (a := L.f j) (congrArg L.f g) bn).symm


end
end Rank.Print


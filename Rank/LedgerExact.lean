import Rank.LedgerGuard
import Rank.LedgerPass

/-! # The table guard is exactly the original MSP guard on covered entries -/
namespace Rank.Gap.Check

open SIT SIT.FragBuss SIT.FragDef SIT.Semantics SIT.Words Blocks.Parser Blocks.Plain Rank.Engine Rank.Warp Rank.Print
open scoped SIT.Sharp
open SIT.Sharp.Recast
noncomputable section
variable {m : Engine} {s : m.X} {d : Outside} {Γ : Frame}


open ModelSchema (Expr)
open ModelSchema.Expr
open Sharp.Syntax.GuardTests
open FragLengthGraph (lengthF)
open FragCheck.Pattern (Occurs)
variable [Engine.Wide m] {L : MarksOn m} {x a b g : T m}

theorem Covers.root (h : Covers L x) : L 0 x.code := h x (.self _ _)

theorem Covers.part (h : Covers L x) (t : Occurs (S0 m) a x) : Covers L a :=
  fun _ r => h _ (r.trans t)

theorem Covers.left (h : Covers L (x ⋄ a)) : Covers L x :=
  h.part ((Occurs.self _ _).left _)
theorem Covers.right (h : Covers L (x ⋄ a)) : Covers L a :=
  h.part ((Occurs.self _ _).right _)

theorem recogExact (x a b g : T m) (l : List Expr) :
    recognized x.code a.code b.code g.code l ↔ ∃ e ∈ l, matchesE x a b g e := by
  apply exists_congr
  intro e
  apply and_congr_right
  intro _
  have j := exact_expr (ρ := env x a b) (σ := positions x.code a.code b.code)
    (by rintro (_|_|_) <;> rfl) e
  rw [j,← eqcode]
  rfl

theorem unaryExact (x a g : T m) : recognized x.code a.code a.code g.code
    (unaryDiagrams lengthF) ↔ Unary lengthF x a g := by
  rw [recogExact]
  simp only [unaryDiagrams,List.mem_cons,or_and_right,exists_or,exists_eq_left,List.not_mem_nil,false_and,exists_false,
    or_false,Unary]

theorem binaryExact (x a b g : T m) : recognized x.code a.code b.code g.code
    (binaryDiagrams lengthF) ↔ Sharp.Syntax.GuardTests.Binary lengthF x a b g := by
  rw [recogExact]
  simp only [binaryDiagrams,List.mem_cons,or_and_right,exists_or,exists_eq_left,List.not_mem_nil,false_and,exists_false,
    or_false,Sharp.Syntax.GuardTests.Binary]

theorem zeroExact (x g : T m) : recognized x.code x.code x.code g.code [zeroC (arg 0)] ↔
    matchesE x x x g (zeroC (arg 0)) := by
  rw [recogExact]
  simp

theorem activeExact {x : T m} (e : L 1 x.code ↔ x.isName) :
    activeCode L x.code ↔ Active x := by
  simp only [activeCode,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true,
    literal,ne_eq,Active,e]
  rw [← eqcode,← eqcode,← eqcode,← eqcode]

def nameLaw : Signal := fun _ L => ∀ x, L 0 x → (L 1 x ↔ spellsVar x)

theorem nameCertified : Certified nameLaw := by
  intro Γ R t
  apply (t (here Γ)).all
  intro Δ p r v a
  have n := (t r).read 1 a
  have b := varSigned a
  exact ((n.imp b).and (b.imp n)).congr (by intros; exact iff_def.symm)

theorem nameExact (h : nameLaw m L) (u : L 0 x.code) : L 1 x.code ↔ x.isName := by
  rw [h _ u,varExact]
  exact ⟨by rintro ⟨v,e,t⟩; rwa [eqcode.mpr e],fun t => ⟨_,rfl,t⟩⟩

theorem sharpExact (h : nameLaw m L) (v : L 0 x.code) (u : Covers L g) :
    sharpCode L x.code g.code ↔ Sharp.Syntax.Guard lengthF x g := by
  rw [sharpCode,activeExact (nameExact h v),zeroExact,Sharp.Syntax.Guard]
  apply and_congr_right
  intro _
  apply or_congr_right
  constructor
  · rintro ⟨a,ma,⟨pa,ne⟩,q⟩
    obtain ⟨a,rfl,_⟩ := (varExact _).mp ((h _ ma).mp pa.1)
    have ta : Arg x a := ⟨(activeExact (nameExact h ma)).mp pa,mt eqcode.mp ne⟩
    rcases q with b | ⟨b,mb,⟨pb,e⟩,r⟩
    · have r := (unaryExact ..).mp b
      exact ⟨a,unary_occurs r,ta,.inl r⟩
    obtain ⟨b,rfl,_⟩ := (varExact _).mp ((h _ mb).mp pb.1)
    have r' := (binaryExact ..).mp r
    obtain ⟨i,j⟩ := binary_occurs r'
    exact ⟨a,i,ta,.inr ⟨b,j,⟨(activeExact (nameExact h mb)).mp pb,mt eqcode.mp e⟩,r'⟩⟩
  rintro ⟨a,i,⟨pa,e⟩,q⟩
  refine ⟨a.code,u a i,⟨(activeExact (nameExact h (u a i))).mpr pa,mt eqcode.mpr e⟩,?_⟩
  rcases q with t|⟨b,j,⟨pb,f⟩,t⟩
  · exact .inl ((unaryExact ..).mpr t)
  exact .inr ⟨b.code,u b j,⟨(activeExact (nameExact h (u b j))).mpr pb,mt eqcode.mpr f⟩,
    (binaryExact ..).mpr t⟩

theorem sharpSound (h : nameLaw m L) (v : L 0 x.code) (t : sharpCode L x.code g.code) :
    Sharp.Syntax.Guard lengthF x g := by
  rw [sharpCode,activeExact (nameExact h v),zeroExact] at t
  refine ⟨t.1,t.2.imp_right ?_⟩
  rintro ⟨a,ma,⟨pa,ne⟩,q⟩
  obtain ⟨a,rfl,_⟩ := (varExact _).mp ((h _ ma).mp pa.1)
  have ta : Arg x a := ⟨(activeExact (nameExact h ma)).mp pa,mt eqcode.mp ne⟩
  rcases q with b | ⟨b,mb,⟨pb,e⟩,r⟩
  · have r := (unaryExact ..).mp b
    exact ⟨a,unary_occurs r,ta,.inl r⟩
  obtain ⟨b,rfl,_⟩ := (varExact _).mp ((h _ mb).mp pb.1)
  have r' := (binaryExact ..).mp r
  obtain ⟨i,j⟩ := binary_occurs r'
  exact ⟨a,i,ta,.inr ⟨b,j,⟨(activeExact (nameExact h mb)).mp pb,mt eqcode.mp e⟩,r'⟩⟩

end
end Rank.Gap.Check


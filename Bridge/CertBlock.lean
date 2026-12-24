import Bridge.CertPlain
import Bridge.BindRows

/-!
# Actual formation and matrix blocks for a retained key

The row reads literal operands from the complete table. The second
part is present exactly for matrices. In the guarded case it includes
the equations of the fully marked guard. Its reader is sharp, its
output is unique, and its width is linear in the source word.
-/
namespace SIT.Sharp.Recast.CertTape.Local
variable [View]
open FragDef FragLengthGraph Grammar Node
noncomputable section
variable {m : World} {p B q w v : m.R.Word} {d : Nat} {W : List Nat}
    {u : Build.Data p d W} {Γ : Ctx m.D}
    {A : WFn m.h Γ} {L : Library W} {F : Γ.X → m.R.Word → Prop}

def extra (L : Library W) (u : Build.Data p d W) (B w : m.R.Word) :=
  (¬(Syntax.exam m).matrix B ∧ w = m.stream.empty) ∨
  ((Syntax.exam m).matrix B ∧ (Row L u true B w ∨ Bind.Rows L u B w))

def Rows (L : Library W) (u : Build.Data p d W) (B w : m.R.Word) :=
  ∃ a c, Row L u false B a ∧ extra L u B c ∧ w = a ⋄ c

def rate (L : Library W) := rowRate L false + (rowRate L true + Bind.rate L)

theorem Rows.exist (L : Library W) (u : Build.Data p d W) (_hb : Mark.retained lengthF p d B) :
    ∃ w, Rows L u B w := by
  obtain ⟨a,h⟩ := form_exists L u B
  by_cases mat : (Syntax.exam m).matrix B
  · obtain ⟨c,g⟩ := matrix_exists L u mat
    exact ⟨_,a,c,h,.inr ⟨mat,g⟩,rfl⟩
  · exact ⟨_,a,_,h,.inl ⟨mat,rfl⟩,rfl⟩

theorem Rows.single (h : Rows L u B w) (g : Rows L u B v) : w=v := by
  obtain ⟨a,c,f,b,rfl⟩ := h
  obtain ⟨i,j,r,s,rfl⟩ := g
  cases f.single r
  apply congrArg (join a)
  rcases b with ⟨n,rfl⟩|⟨m,h⟩ <;> rcases s with ⟨n',rfl⟩|⟨m',g⟩
  · rfl
  · exact (n m').elim
  · exact (n' m).elim
  rcases h with h|h <;> rcases g with g|g
  · exact h.single g
  · exact (h.no_guard g).elim
  · exact (g.no_guard h).elim
  · exact h.single g

theorem Rows.bound (h : Rows L u B w) : m.O.le (m.h.size w) (Padded.width (rate L) B) := by
  obtain ⟨a,c,f,b,rfl⟩ := h
  have hc : m.O.le (m.h.size c) (Padded.width (rowRate L true + Bind.rate L) B) := by
    rcases b with ⟨_,rfl⟩|⟨_,k|k⟩
    · rw [size_empty]; exact m.R.least _
    · exact m.R.trans k.bound (widen (Nat.le_add_right ..))
    · exact m.R.trans k.bound (widen (Nat.le_add_left ..))
  rw [size_cat,Padded.width,rate,← m.R.add_emb,← m.h.mul_eq,m.R.add_mul,m.h.mul_eq,m.h.mul_eq]
  exact m.R.add_le_add f.bound hc

private theorem extra_def (L : Library W) (hr : u.Readers Γ) (hb : Counted m Γ A)
    (hF : Build.OnWords m Γ F) :
    Pred m.O Γ (fun y => ∃ w, extra L u (A y) w ∧ F y w) := by
  have mat := hb.matrix lengthF
  let r : Ext Γ Γ id := ⟨Nat.le_refl _,fun h => h⟩
  refine ((mat.neg.and (hF r (WordDef.empty m Γ))).or (mat.and
    ((Row.defn L hr hb true (F:=F) hF).or (Bind.Rows.defn L hr hb (F:=F) hF)))).congr ?_
  intro y
  constructor
  · rintro (⟨n,g⟩|⟨h,⟨v,a,g⟩|⟨v,b,g⟩⟩)
    · exact ⟨_,.inl ⟨n,rfl⟩,g⟩
    · exact ⟨_,.inr ⟨h,.inl a⟩,g⟩
    · exact ⟨_,.inr ⟨h,.inr b⟩,g⟩
  · rintro ⟨w,⟨n,rfl⟩|⟨h,a|b⟩,g⟩
    · exact .inl ⟨n,g⟩
    · exact .inr ⟨h,.inl ⟨w,a,g⟩⟩
    · exact .inr ⟨h,.inr ⟨w,b,g⟩⟩

theorem Rows.defn (L : Library W) (hr : u.Readers Γ) (hb : Counted m Γ A)
    (hF : Build.OnWords m Γ F) :
    Pred m.O Γ (fun y => ∃ w, Rows L u (A y) w ∧ F y w) := by
  refine (Row.defn L hr hb false (F := fun y a => ∃ c, extra L u (A y) c ∧ F y (a ⋄ c)) ?_).congr ?_
  · intro Δ r e a ha
    apply extra_def L (hr.lift e) (hb.lift e) (F := fun y c => F (r y) (a y ⋄ c))
    intro Θ _ g c hc
    exact hF (e.comp g) ((ha.lift g).cat hc)
  · intro y
    exact ⟨fun ⟨a,h,c,k,v⟩ => ⟨_,⟨a,c,h,k,rfl⟩,v⟩,fun ⟨_,⟨a,c,h,k,rfl⟩,v⟩ => ⟨a,h,c,k,v⟩⟩

theorem Rows.run (h : Rows L u B w) (hb : Mark.retained lengthF p d B)
    (hq : ValidPrefix q) (early : prior u B q)
    (names : Mark.marked lengthF p d B → ReadyNames u B q)
    (guard : Mark.marked lengthF p d B → (Syntax.exam m).matrix B → Bind.ReadyNames u B q) :
    ValidPrefix (q ⋄ w) ∧ Facts u B (q ⋄ w) := by
  obtain ⟨a,c,f,b,rfl⟩ := h
  have ok := f.run hb hq early names (by simp)
  have seen := m.stream.accept_member _ ok
  rw [← assoc]
  rcases b with ⟨n,rfl⟩|⟨mat,v⟩
  · rw [rightId]
    exact ⟨ok.1,seen,fun h => (n h).elim⟩
  have prior' : prior u B (q ⋄ a) := fun A r lt =>
    stable u ((Pref.refl _).extend _) (early A r lt)
  have g : m.stream.accept (Recast.labels m) ((q ⋄ a) ⋄ c) (Field.matrix.line (u.term B)) := by
    rcases v with v|v
    · apply v.run hb ok.1 prior' _ (fun _ => mat)
      intro mark t x f h j k y e l d g
      exact m.stream.member_left (names mark t x f h j k e l d g)
    · apply v.run ok.1 prior'
      intro t ρ a first
      have n := guard v.1 mat t ρ a first
      exact ⟨fun j hj y h => m.stream.member_left (n.1 j hj y h),
        fun j hj ne y z l r => m.stream.member_left (n.2 j hj ne y z l r)⟩
  exact ⟨g.1,m.stream.member_left seen,fun _ => m.stream.accept_member _ g⟩

end
end SIT.Sharp.Recast.CertTape.Local

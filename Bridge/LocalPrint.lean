import Bridge.Requests

/-! # Concatenating literal certificate blocks with their width estimates -/
namespace SIT.Sharp.Recast.Replay
variable [View]
open FragDef FragLengthGraph CertTape
noncomputable section
variable {m : World} {p B w v q : m.R.Word} {W : List Nat} {d i j : Nat}
  {u : Build.Data p d W} {c : Axiom.Collection W} {Γ : Ctx m.D}
  {S T : Build.Map m}

structure Print (u : Build.Data p d W) (i : Nat) (S : Build.Map m) : Prop where
  existsWord : ∀ {B}, Mark.retained lengthF p d B → ∃ w, S B w
  single : Build.Functional S
  bound : ∀ {B w}, S B w → m.O.le (m.h.size w) (Padded.width i B)
  defn : ∀ {Γ : Ctx m.D}, u.Readers Γ → ∀ {B : WFn m.h Γ}, Counted m Γ B →
    ∀ {F : Γ.X → m.R.Word → Prop}, Build.OnWords m Γ F →
    Pred m.O Γ (fun y => ∃ w, S (B y) w ∧ F y w)

def thenPrint (S T : Build.Map m) : Build.Map m :=
  fun B w => ∃ a b, S B a ∧ T B b ∧ w = a ⋄ b

theorem Print.seq (h : Print u i S) (g : Print u j T) :
    Print u (i+j) (thenPrint S T) := by
  constructor
  · intro B hb
    obtain ⟨a,x⟩ := h.existsWord hb
    obtain ⟨b,y⟩ := g.existsWord hb
    exact ⟨_,a,b,x,y,rfl⟩
  · rintro _ _ _ ⟨a,b,x,y,rfl⟩ ⟨a',b',x',y',rfl⟩
    rw [h.single x x',g.single y y']
  · rintro B _ ⟨a,b,x,y,rfl⟩
    rw [size_cat,Padded.width,← m.R.add_emb,← m.h.mul_eq,m.R.add_mul,m.h.mul_eq,m.h.mul_eq]
    exact m.R.add_le_add (h.bound x) (g.bound y)
  · intro Γ hr B hb F hf
    refine (h.defn hr hb (F := fun y a => ∃ b, T (B y) b ∧ F y (a ⋄ b)) ?_).congr ?_
    · intro Δ r e a ha
      apply g.defn (hr.lift e) (hb.lift e) (F := fun y b => F (r y) (a y ⋄ b))
      intro Θ _ l b hb
      exact hf (e.comp l) ((ha.lift l).cat hb)
    · exact fun _ => ⟨fun ⟨a,x,b,y,t⟩ => ⟨_,⟨a,b,x,y,rfl⟩,t⟩,
        fun ⟨_,⟨a,b,x,y,rfl⟩,t⟩ => ⟨a,x,b,y,t⟩⟩

theorem facts (L : Node.Library W) (u : Build.Data p d W) :
    Print u (Local.rate L) (Local.Rows L u) :=
  ⟨fun {_} => Local.Rows.exist L u,fun {_ _ _} => Local.Rows.single,
    fun {_ _} => Local.Rows.bound,fun {_} hr {_} hb {_} => Local.Rows.defn L hr hb⟩

def Delivers (u : Build.Data p d W) (c : Axiom.Collection W) (S : Build.Map m) :=
  ∀ {B w q}, S B w → Mark.retained lengthF p d B → ValidPrefix q → Local.prior u B q →
    AnswersAt u c B q → ValidPrefix (q ⋄ w) ∧ Facts u B (q ⋄ w)

theorem deliver (L : Node.Library W) (u : Build.Data p d W) (c : Axiom.Collection W)
    (plainOK : ∀ {B w q}, S B w → ValidPrefix q →
      Names.Answers u Local.jobList (Local.task u) B q →
      ValidPrefix (q ⋄ w) ∧ Local.ReadyNames u B (q ⋄ w))
    (guardOK : ∀ {B w q}, T B w → Mark.retained lengthF p d B → ValidPrefix q →
      Names.Answers u Node.Bind.jobList Node.Bind.task B q →
      ValidPrefix (q ⋄ w) ∧ Node.Bind.ReadyNames u B (q ⋄ w)) :
    Delivers u c (thenPrint S (thenPrint T (Local.Rows L u))) := by
  rintro B _ q ⟨a,_,x,⟨b,e,y,z,rfl⟩,rfl⟩ hb good prior h
  obtain ⟨ga,na⟩ := plainOK x good (plain h)
  have ex := (Pref.refl q).extend a
  obtain ⟨gb,nb⟩ := guardOK y hb ga (guard (Names.Answers.stable ex h))
  rw [← assoc,← assoc]
  apply z.run hb gb (fun _ r lt => stable u (ex.extend b) (prior _ r lt)) _ (fun _ _ => nb)
  intro _ t v f g j e w k l hl ok
  exact m.stream.member_left (na t v f g j e k l hl ok)
end
end SIT.Sharp.Recast.Replay

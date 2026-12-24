import Bridge.CertDeliver
import Bridge.BindRowBase

/-! # A single bounded local certificate block -/
namespace SIT.Sharp.Recast.CertTape.Local
variable [View]
open FragDef FragLengthGraph Grammar Words Node
open Recast.Names (wrappedWord)
open Node.Plain (J need wordOf)
open FragModal.Model (cost)
noncomputable section
variable {m : World} {p B q w v : m.R.Word} {d : Nat} {W : List Nat}
    {u : Build.Data p d W} {t : Tok} {Γ : Ctx m.D}
    {A : WFn m.h Γ} {b : Bool} {L : Library W} {F : Γ.X → m.R.Word → Prop}

def fixedArg (m : World) := m.R.word (word (Form.eq 0 0))
def fixed (m : World) (L : Library W) (b : Bool) :=
  Syntax.block (fun _ => fixedArg m) (L.defaultRows b)

def Row (L : Library W) (u : Build.Data p d W) (b : Bool) (B w : m.R.Word) :=
  (¬ Mark.marked lengthF p d B ∧ w = fixed m L b) ∨
  (Mark.marked lengthF p d B ∧ ∃ t x f, Args u B t x f ∧ Plain.allowed t b ∧
      w = Syntax.block f (L.plain.rows t b))

theorem Row.single (h : Row L u b B w) (g : Row L u b B v) : w=v := by
  rcases h with ⟨no,rfl⟩|⟨mk,t,x,f,r,_,rfl⟩ <;>
    rcases g with ⟨abs,rfl⟩|⟨pos,s,y,g,z,_,rfl⟩
  · rfl
  · exact (no pos).elim
  · exact (abs mk).elim
  obtain ⟨rfl,_,rfl⟩ := r.unique z
  rfl

theorem Row.run (h : Row L u b B w) (hb : Mark.retained lengthF p d B)
    (hq : ValidPrefix q) (early : prior u B q)
    (names : Mark.marked lengthF p d B → ReadyNames u B q)
    (mat : b → (Syntax.exam m).matrix B) :
    m.stream.accept (Recast.labels m) (q ⋄ w) ((Plain.request b).line (u.term B)) := by
  rcases h with ⟨no,rfl⟩|⟨mk,t,x,f,r,ok,rfl⟩
  · rw [((u.term_equation hb).resolve_left (fun h => no h.1)).2]
    exact L.defaultRun _ hq (tallies.form_word _)
  · exact r.run mk L ok mat hq early (names mk)

theorem Row.defn (L : Library W) (hr : u.Readers Γ) (hb : Counted m Γ A)
    (b : Bool) (hF : Build.OnWords m Γ F) :
    Pred m.O Γ (fun y => ∃ w, Row L u b (A y) w ∧ F y w) := by
  have mark := Mark.marked_def lengthF d hr.input hb.toWordDef
  have fixedDef : WordDef m Γ (fun _ => fixed m L b) :=
    WordDef.block (f := fun _ _ => fixedArg m) (fun _ => .word m Γ _) _
  let r : Ext Γ Γ id := ⟨Nat.le_refl _,fun h => h⟩
  refine ((mark.neg.and (hF r fixedDef)).or (mark.and (Args.bind hr hb
    (F := fun y t _ f => Plain.allowed t b ∧ F y (Syntax.block f (L.plain.rows t b))) ?_))).congr ?_
  · intro t _ Δ s e a f _ hf
    have v := hF e (WordDef.block (f:=f) hf (L.plain.rows t b))
    by_cases ok : Plain.allowed t b
    · exact v.congr (by simp [ok])
    · exact ((hf 0).eq (hf 0)).neg.congr (by simp [ok])
  · intro y
    constructor
    · rintro (⟨n,g⟩|⟨h,t,x,f,a,k,g⟩)
      · exact ⟨_,.inl ⟨n,rfl⟩,g⟩
      · exact ⟨_,.inr ⟨h,t,x,f,a,k,rfl⟩,g⟩
    · rintro ⟨_,⟨n,rfl⟩|⟨h,t,x,f,a,k,rfl⟩,g⟩
      · exact .inl ⟨n,g⟩
      · exact .inr ⟨h,t,x,f,a,k,g⟩

def amount (L : Library W) (b : Bool) (t : Tok) :=
  cost (L.plain.rows t b) * (Build.rate W + 1)
def rowRate (L : Library W) (b : Bool) :=
  cost (L.defaultRows b) * ((word (Form.eq 0 0)).length + 1) +
    (formTags.map (amount L b)).sum

omit [View] in
theorem widen {i j : Nat} (h : i ≤ j) :
    m.O.le (Padded.width i B) (Padded.width j B) :=
  m.h.discrete.mul_mono _ ((m.R.le ..).mpr h)

theorem Row.bound (h : Row L u b B w) :
    m.O.le (m.h.size w) (Padded.width (rowRate L b) B) := by
  rcases h with ⟨_,rfl⟩|⟨mk,t,x,f,r,_,rfl⟩
  · apply m.R.trans _ (widen (Nat.le_add_right _ _))
    apply m.R.trans (Padded.block_size (fixedArg m) (f:=fun _ : Bool => fixedArg m)
      (fun _ => m.R.refl _) (L.defaultRows b))
    rw [fixedArg,size_word,Padded.width,← m.R.mul_emb,m.h.mul_eq,← m.R.add_emb,m.h.add_eq,m.h.emb_one]
    rw [← m.h.mul_eq,← m.h.mul_eq,← m.h.mul_eq]
    exact m.R.le_mul_of_pos_right _ ((m.R.pos_iff (m.O.succ (m.h.size B))).mpr
      (by rw [m.h.emb_zero]; exact m.h.discrete.succ_ne_zero _))
  · have z (xs : List Tok) (ht : t ∈ xs) : amount L b t ≤ (xs.map (amount L b)).sum := by
      induction xs with
      | nil => simp at ht
      | cons a xs ih =>
        rw [List.map_cons,List.sum_cons]
        rcases List.mem_cons.mp ht with rfl|e
        · exact Nat.le_add_right _ _
        · exact Nat.le_trans (ih e) (Nat.le_add_left _ _)
    have fit (i : J) : Build.Bounded (Build.rate W) B (f i) := by
      unfold Build.Bounded; rw [m.h.mul_eq]
      exact m.R.trans ((size_le ..).mpr (r.fits mk i)) (u.term_size (.inl mk))
    exact m.R.trans (Axiom.literal_size (Build.rate W) fit _)
      (widen (Nat.le_trans (z formTags r.1) (Nat.le_add_left _ _)))

theorem Row.no_guard (h : Row L u true B w) (r : Bind.Rows L u B v) : False := by
  obtain ⟨mark,_,a,c,e,_⟩ := r.enabled
  obtain ⟨_,t,_,_,args,b,_⟩ := h.resolve_left (fun k => k.1 mark)
  exact (b.2 rfl).1 (List.cons.inj (m.R.word_inj
    (FragWord.Word.same_cut m.ind (args.2.1.symm.trans e) rfl).1)).1

theorem form_exists (L : Library W) (u : Build.Data p d W) (B : m.R.Word) :
    ∃ w, Row L u false B w := by
  by_cases mark : Mark.marked lengthF p d B
  · obtain ⟨t,x,f,g⟩ := exists_args mark u
    exact ⟨_,.inr ⟨mark,t,x,f,g,⟨g.1,by simp⟩,rfl⟩⟩
  · exact ⟨_,.inl ⟨mark,rfl⟩⟩

theorem matrix_exists (L : Library W) (u : Build.Data p d W) (mat : (Syntax.exam m).matrix B) :
    ∃ w, Row L u true B w ∨ Bind.Rows L u B w := by
  by_cases mark : Mark.marked lengthF p d B
  · obtain ⟨t,x,f,g⟩ := exists_args mark u
    by_cases e : t = .all
    · subst t
      obtain ⟨w,h⟩ := Bind.exist L u mark mat
        ⟨x 0,x 1,g.2.1,(g.2.2.2 0).1,(g.2.2.2 1).1⟩
      exact ⟨w,.inr h⟩
    have ne : t ≠ .bd := by
      rintro rfl
      rw [g.2.1] at mat
      exact Syntax.matrix_bd mat
    exact ⟨_,.inl (.inr ⟨mark,t,x,f,g,⟨g.1,fun _ => ⟨e,ne⟩⟩,rfl⟩)⟩
  · exact ⟨_,.inl (.inl ⟨mark,rfl⟩)⟩

end
end SIT.Sharp.Recast.CertTape.Local

import SIT.SharpCells
import SIT.SharpQueueDef

/-!
# Generating the sorted queue tape

The cell instruction depends only on earlier positions, including for
malformed candidate tapes. It supplies zero when no bounded issue is
possible. This is distinct from the delimiter.
-/
namespace SIT.Sharp.Queue
open FragBuss FragDef Semantics
variable {D : Type} {R : Ops D}

def Emit (R : Ops D) (z sep : D) (K : Test D) (L : Letters D) (W : Test D) (s d : D) :=
  Issue R z sep K L W s d ∨ (d = R.zero ∧ ∀ e, R.le e (R.len z) → ¬Issue R z sep K L W s e)

section Causal
variable (H : R.Models 0) {z sep n s t i a p d : D}
  {K W V : Test D} {L : Letters D}
  (same : ∀ q c, ¬R.le s q → (W q c ↔ V q c))

include H same in
private theorem start_same (le : R.le t s) :
    Start R z sep W t p → Start R z sep V t p := by
  rintro ⟨pt,prev,clear⟩
  refine ⟨pt,?_,?_⟩
  · rcases prev with h|⟨q,b,qeq,atq⟩
    · exact .inl h
    · have lt := succ_not_le H (qeq.symm ▸ H.discrete.trans pt le)
      exact .inr ⟨q,b,qeq,(same q sep lt).mp atq⟩
  · intro q b lo hi v
    exact clear q b lo hi ((same q sep (fun bad => hi (H.discrete.trans le bad))).mpr v)

include H same in
private theorem done_same :
    Done R z sep L W s i a → Done R z sep L V s i a := by
  rintro ⟨p,bp,q,bq,lt,st,last,size,copy⟩
  have le := (H.discrete.total _ _).resolve_right lt
  refine ⟨p,bp,q,bq,lt,start_same H same le st,(same q sep lt).mp last,size,?_⟩
  intro j bj hj
  obtain ⟨c,bc,l,w⟩ := copy j bj hj
  have lj : ¬ R.le s (R.add p j) := by
    intro bad
    apply lt
    rw [← size]
    exact H.discrete.trans bad (add_l H _ ((H.discrete.total ..).resolve_right hj))
  exact ⟨c,bc,l,(same _ _ lj).mp w⟩

include H same in
private theorem first_same :
    First R z sep K L W s i a ↔ First R z sep K L V s i a := by
  have agree (i a : D) : Pending R z sep K L W s i a ↔ Pending R z sep K L V s i a :=
    and_congr Iff.rfl (not_congr ⟨done_same H same,
      done_same H (fun j c h => (same j c h).symm)⟩)
  simp only [First,agree]

include H same in
private theorem issue_same :
    Issue R z sep K L W s d → Issue R z sep K L V s d := by
  rintro ⟨i,bi,a,ba,k,bk,⟨f,p,bp,st,e⟩,g⟩
  exact ⟨i,bi,a,ba,k,bk,⟨(first_same H same).mp f,p,bp,
    start_same H same (H.discrete.refl _) st,e⟩,g⟩

include H same in
theorem Emit.congr : Emit R z sep K L W s d ↔ Emit R z sep K L V s d := by
  have agree (c) : Issue R z sep K L W s c ↔ Issue R z sep K L V s c :=
    ⟨issue_same H same,issue_same H (fun j e h => (same j e h).symm)⟩
  simp only [Emit,agree]

variable {u : D}
private theorem issue_fits (src : Source R z sep n K L) (sepSize : R.le sep (R.len z))
    (sepFits : R.le (R.len sep) (R.len u))
    (letters : ∀ {i a j d}, K i a → ¬R.le a j → L i j d → R.le (R.len d) (R.len u))
    (h : Issue R z sep K L W s d) :
    R.le d (R.len z) ∧ R.le (R.len d) (R.len u) := by
  obtain ⟨i,_,a,_,k,_,v,(⟨_,rfl⟩|⟨lt,l⟩)⟩ := h
  · exact ⟨sepSize,sepFits⟩
  · obtain ⟨e,b,h,_⟩ := src.token v.1.1.1 lt
    exact ⟨(src.single v.1.1.1 lt h l) ▸ b,letters v.1.1.1 lt l⟩

end Causal

variable {Γ : Ctx D} {σ : Val D} {x : Γ.X}
    {K : Γ.X → Test D} {L : Γ.X → Letters D} {z sep n u : Fn Γ}

theorem Emit.defn (hz : Num R Γ z) (hsep : Num R Γ sep) (hn : Num R Γ n) (hu : Num R Γ u)
    (hK : RuleDef R Γ K) (hL : TransDef R Γ L) :
    TransDef R Γ (fun y s w => Emit R (z y) (sep y) (K y) (L y)
      (Cell R (z y) (u y) (R.succ (n y)) w) s) := by
  intro Δ r e s w d hs hw hd
  let W : Δ.X → Test D := fun y => Cell R (z (r y)) (u (r y)) (R.succ (n (r y))) (w y)
  have hW : RuleDef R Δ W :=
    fun {_ _} f {_ _} hi hc => Cell.definable (hz.lift (e.comp f)) (hu.lift (e.comp f))
      (hn.succ.lift (e.comp f)) (hw.lift f) hi hc
  unfold Emit
  apply (Issue.defn (hz.lift e) (hsep.lift e) (hK.lift e) (hL.lift e) hW hs hd).or
  apply (hd.eqS (Num.zero R Δ)).and
  apply (hz.lift e).sharpAll
  intro Θ v f b hb
  let g := e.comp f
  exact (Issue.defn (hz.lift g) (hsep.lift g) (hK.lift g) (hL.lift g) (hW.lift f)
    (hs.lift f) hb).neg

theorem generate (H : R.Models 0) (hx : Γ.sat σ x)
    (hz : Num R Γ z) (hsep : Num R Γ sep) (hn : Num R Γ n) (hu : Num R Γ u)
    (hK : RuleDef R Γ K) (hL : TransDef R Γ L)
    (src : Source R (z x) (sep x) (n x) (K x) (L x))
    (small : R.le (R.succ (n x)) (R.len (z x))) {a : D}
    (cap : R.le (R.mul (R.succ (n x)) (R.len (u x))) (R.len a))
    (ne : sep x ≠ R.zero) (sepSize : R.le (sep x) (R.len (z x)))
    (sepFits : R.le (R.len (sep x)) (R.len (u x)))
    (letters : ∀ {i a j d}, K x i a → ¬R.le a j → L x i j d → R.le (R.len d) (R.len (u x))) :
    ∃ w, R.le (R.len w) (R.mul (R.succ (n x)) (R.len (u x))) ∧
      Printed R (z x) (sep x) (R.succ (n x)) (K x) (L x)
        (Cell R (z x) (u x) (R.succ (n x)) w) := by
  let T := fun (y : Γ.X) s w => Emit R (z y) (sep y) (K y) (L y)
    (Cell R (z y) (u y) (R.succ (n y)) w) s
  obtain ⟨w,bound,printed⟩ := cellTape H (T := T) hx hz hu hn.succ
    (Emit.defn hz hsep hn hu hK hL) small cap (fun _ _ _ _ same _ => Emit.congr H same)
  let W := Cell R (z x) (u x) (R.succ (n x)) w
  let I := Issue R (z x) (sep x) (K x) (L x) W
  have step (i d : D) (lt : ¬R.le (R.succ (n x)) i) (h : W i d) : T x i w d := by
    obtain ⟨e,atE,follow⟩ := printed _ lt
    rw [Cell.unique H h atE]
    apply follow
    by_cases yes : ∃ c, R.le c (R.len (z x)) ∧ I i c
    · obtain ⟨c,bc,g⟩ := yes
      exact ⟨c,bc,(issue_fits src sepSize sepFits letters g).2,.inl g⟩
    · exact ⟨R.zero,H.discrete.least _,by rw [H.len_zero]; exact H.discrete.least _,
        .inr ⟨rfl,fun d bd g => yes ⟨d,bd,g⟩⟩⟩
  refine ⟨w,bound,fun {_ _ _} _ => Cell.unique H,?_,?_⟩
  · intro i d lt req
    obtain ⟨e,atE,_⟩ := printed _ lt
    have fit := issue_fits src sepSize sepFits letters req
    have ok := (step _ _ lt atE).resolve_right (fun no => no.2 d fit.1 req)
    rw [req.unique H src ok]
    exact atE
  · intro i lt h
    exact (step _ _ lt h).resolve_right (fun no => ne no.1)

end SIT.Sharp.Queue

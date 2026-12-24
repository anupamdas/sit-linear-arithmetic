import SIT.FragCalcNameGuarded

/-!
# Explicit inequality with a fixed variable name

The variable-absence test against name 1 needs an arithmetic inequality.
Use the disjointness proof with a description of that fixed name, followed
by a fixed proof that its literal code satisfies its description. This
works for each standard index. No further induction on names is needed.
-/
namespace SIT.FragName.Templates
open Form Semantics FragModal FragModal.Model FragModal.Replay FragCalc.Stable
open FragCheck.Pattern FragCheck.Pattern.Printed Words
variable {T : Theory} {m : Model T} {g : Syntax m} {hp : T.Positive}
    {v x y : m.R.Word} {W : List Nat}

def numeral (j : Nat) := Numeral.num 0 (pack (varWord j))

def introLiteral (W : List Nat) (j : Nat) : Fm :=
  all 0 (imp (numeral j) (desc W (Names.encode j)))

theorem introLiteral_provable (hp : T.Positive) (hw : 0 ∉ W) (j : Nat) :
    T.Proves (introLiteral W j) := by
  refine (proves_iff (A := introLiteral W j) T ⟨Numeral.wf ..,desc_wf _ _⟩).mpr ?_
  intro m σ
  simp only [introLiteral,numeral,Str.sat,sat_desc hp m hw,Names.index_encode,m.R.toStandard.num_iff]
  exact fun _ h => h

def exclude (j : Nat) : F :=
  imp differing (imp (all 0 (imp (numeral j).embed (hole true 0)))
    (all 0 (imp (hole false 0) (neg (numeral j).embed))))

theorem exclude_stable (T : Theory) (j : Nat) :
    ∃ xs : List Nat, ∀ W, (∀ i ∈ xs, i ≠ 0 → i ∈ W) →
      FragCalc.Stable T.allowed T.axioms ((exclude j).subst (pass W 0)) := by
  have wf : ((numeral j).embed : F).WF := (Aux.wf_embed _).mpr (Numeral.wf ..)
  refine FragCalc.semantic_template (A := exclude j) T.wf ⟨⟨trivial,trivial⟩,⟨wf,trivial⟩,trivial,wf⟩ ?_ 0
  intro D nd M hb hi U σ
  simp only [exclude,differing,apart,Aux.sat]
  exact fun h e x a u => h x a (e x u)

noncomputable def deny (hp : T.Positive) (j : Nat) (x : m.R.Word) :=
  print hp (fun _ : Bool => x) (all 0 (imp (hole false 0) (neg (numeral j).embed)))

theorem intro_word (hp : T.Positive) (m : Model T) (W : List Nat) (j : Nat) :
    m.R.word (word (introLiteral W j)) =
      print (m := m) hp (fun _ : Bool => m.R.word (word (desc W (Names.encode j))))
        (all 0 (imp (numeral j).embed (hole true 0))) := by
  rw [introLiteral,word,literal_cons hp,literal_append hp,word,literal_cons hp .imp,
    literal_append hp,print,print,print_embed]
  rfl

theorem exclude_word (hp : T.Positive) (W : List Nat) (j : Nat)
    (eq : wrap hp W y = m.R.word (word (desc W (Names.encode j)))) :
    print hp (fun i : Bool => if i then y else x) ((exclude j).subst (pass W 0)) =
      impW hp m (apartLine hp (wrap hp W x) (wrap hp W y))
        (impW hp m (m.R.word (word (introLiteral W j))) (deny hp j (wrap hp W x))) := by
  rw [intro_word hp,← eq]
  have h (i : Bool) : pass W 0 i 0 = prev W i := rfl
  simp only [exclude,differing,apart,subst,h,subst_embed,deny,apartLine,arg,Logic.atVar,
    fol,if_true,print,print_prev hp,print_embed]
  rfl

def pay (W : List Nat) (j d e k : Nat) :=
  (1 + (varWord j).length) *
    (d+((e+(((budget W+1)*k)+((budget W+1)*k)))+(e+(((budget W+1)*k)+((budget W+1)*k)))))

theorem exclude_step {d e k j : Nat} (c : Closed hp g)
    (f : Fixed hp ((exclude j).subst (pass W 0)) k)
    (hx : Describes hp g W v x) (hy : Describes hp g W (m.R.word (varWord j)) y)
    (a : Proof hp g (power m.R (m.R.mulFn v.scale (m.R.word (varWord j)).scale) e)
      (apartLine hp (wrap hp W x) (wrap hp W y)))
    (b : Proof hp g (power m.R (m.R.emb 16) d) (m.R.word (word (introLiteral W j)))) :
    Proof hp g (power m.R v.scale (pay W j d e k)) (deny hp j (wrap hp W x)) := by
  obtain ⟨hv,ox,lx⟩ := hx.out
  obtain ⟨_,oy,ly⟩ := hy.out
  have step := pair_apply f c ox oy hv lx ly
  rw [exclude_word hp W j hy.literal] at step
  have ok : Ok hp g (deny hp j (wrap hp W x)) := ok_print c (fun _ => ox.wrap c W) _
  have r := step.mp a ((ok_word c _).imp c ok)
  have le : m.M.le (m.R.emb 16) (m.R.mulFn v.scale (m.R.word (varWord j)).scale) := m.R.trans hv.scale_bound
    (FragWord.Word.left_le_cat_scale (m.weak hp) v (m.R.word (varWord j)))
  have pr := r.mp (b.mono (power_mono le d)) ok
  simp only [← power_add] at pr
  apply pr.mono
  rw [pay,← compound]
  apply power_mono
  rw [power_add,power,power,m.R.one_mul]
  exact m.R.mul_le_mul (m.R.refl _) (lit_bound hv.scale_bound _)

end SIT.FragName.Templates

namespace SIT.FragCheck.GuardBridge
open Form Semantics FragModal FragModal.Model FragModal.Replay FragBuss FragDef
open FragPresentation FragName.Templates Words

variable {i : Nat} (hi : 1 ≤ i) {L : Fm} (hL : Clean L)

/-- The output line states the correct arithmetic equality or
    inequality for an arbitrary internal name and a fixed index. -/
def Test (W : List Nat) (j C : Nat) : Prop :=
  ∀ {D : Type} {R : Ops D} (H : R.Models i) (hl : Means R L)
    {v x : H.ring.Word}, description H hi hL hl W v x →
    let m := model H hL hl
    let hp := pos hL.wf hi
    let u := wrap (m := m) hp W x
    let proves := Proof hp (tests H hi hL hl) (power H.ring v.scale C)
    (v = H.ring.word (varWord j) → proves (nameLiteral (m := m) hp j u)) ∧
    (v ≠ H.ring.word (varWord j) → proves (deny (m := m) hp j u))

theorem tests_for {W : List Nat} (hw : 0 ∉ W) {e : Nat}
    (sep : Separation (pos hL.wf hi) i hi W e) {j : Nat}
    (stable : FragCalc.Stable (theory L hL.wf i).allowed (theory L hL.wf i).axioms
      ((exclude j).subst (pass W 0))) : ∃ C, Test hi hL W j C := by
  let hp := pos hL.wf hi
  obtain ⟨J,hJ⟩ := literal hp hw j
  obtain ⟨d,hd⟩ := Proof.fixed (hp := hp) (introLiteral_provable hp hw j)
  obtain ⟨k,hk⟩ := fixed_bound (hp := hp)
    (A := fun _ _ => (exclude j).subst (pass W 0)) (fun _ _ => stable)
  refine ⟨J+pay W j d e k,?_⟩
  intro D R H hl v x a
  have c := closed H hi hL hl
  have a' : Describes hp (GuardBridge.tests H hi hL hl) W v x := a
  constructor
  · intro eq
    subst v
    obtain ⟨_,_,tr,hx⟩ := a'
    exact (hJ c tr hx).mono (power_le_power _ (Nat.le_add_right _ _))
  · intro ne
    obtain ⟨y,h⟩ := description_total H hi hL hl W
      (FragWord.Word.var_name (model H hL hl |>.weak hp).laws H.ring j)
    have b : Describes hp (GuardBridge.tests H hi hL hl) W (H.ring.word (varWord j)) y := h
    have apart : Proof hp (GuardBridge.tests H hi hL hl)
        (power H.ring (H.ring.mulFn v.scale (H.ring.word (varWord j)).scale) e)
        (apartLine (m := model H hL hl) hp (wrap (m := model H hL hl) hp W x)
          (wrap (m := model H hL hl) hp W y)) := by
      obtain ⟨_,_,tr,hx⟩ := a
      obtain ⟨_,_,ts,hy⟩ := h
      let Γ : Ctx D := ⟨Unit,0,fun _ _ => True,fun _ _ _ _ => trivial⟩
      have hu : Γ.sat (fun _ => R.zero) () := trivial
      exact sep c (labels_def H hi hL hl Γ).sig hu tr ts hx hy ne
    exact (exclude_step c (hk false false) a' b apart (hd _ _ c)).mono
      (power_le_power _ (Nat.le_add_left _ _))

theorem distinguished :
    ∃ xs : List Nat, ∀ W, 0 ∉ W → (∀ x ∈ xs, x ≠ 0 → x ∈ W) →
      ∃ C E J K, Certificates (pos hL.wf hi) i hi W C ∧
        Separation (pos hL.wf hi) i hi W E ∧ Test hi hL W 0 J ∧ Test hi hL W 1 K := by
  obtain ⟨xs,p⟩ := blocks hi (pos hL.wf hi)
  obtain ⟨ys,q⟩ := exclude_stable (theory L hL.wf i) 0
  obtain ⟨zs,r⟩ := exclude_stable (theory L hL.wf i) 1
  refine ⟨xs++(ys++zs),?_⟩
  intro W hw h
  obtain ⟨C,E,c,s⟩ := p W hw (fun x hx => h x (List.mem_append_left _ hx))
  obtain ⟨J,a⟩ := tests_for hi hL hw s (q W
    (fun x hx => h x (List.mem_append_right _ (List.mem_append_left _ hx))))
  obtain ⟨K,b⟩ := tests_for hi hL hw s (r W
    (fun x hx => h x (List.mem_append_right _ (List.mem_append_right _ hx))))
  exact ⟨C,E,J,K,c,s,a,b⟩

end SIT.FragCheck.GuardBridge

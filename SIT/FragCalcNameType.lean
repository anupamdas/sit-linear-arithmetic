import SIT.FragCalcNameNodes

/-!
# Projecting name proofs onto the node certificate format

For plain syntax and rank requests the name test alone suffices. In
absence requests a second premise excludes the distinguished name 1.
No literal printing or structural operation in the proof checker is
changed by the projection.
-/
namespace SIT.FragNode.Names
open Form Semantics FragBuss FragModal FragModal.Replay FragPositive
open FragName.Templates FragCheck.GuardBridge FragDef Words
noncomputable section

variable {D : Type} {R : Ops D} {i : Nat} {H : R.Models i} {hi : 1 ≤ i}
  {W : List Nat} {C E K : Nat} {v w x y a q : H.ring.Word}

def varType (b : Bool) := if b then conj isName.body (neg (numeral 1)) else isName.body

def extra (b z : Bool) (P : Family) :=
  if b then all 0 (imp (P 0) (neg (numeral 1).embed)) else cert z P

def project (b z : Bool) (P : Family) :=
  imp (cert z P) (imp (extra b z P) (NodeCert.cert (varType b) P))

theorem varType_wf (b : Bool) : (varType b).WF := by
  cases b
  · exact isName.wf
  · exact ⟨isName.wf,Numeral.wf ..⟩

theorem project_raw (hi : 1 ≤ i) (b z : Bool) :
    FragCalc.Provable (T i).allowed (T i).axioms (project b z (hole false)) := by
  have wf : (cert z (hole false)).WF := cert_wf _ (fun _ => trivial)
  have we : (extra b z (hole false)).WF := by
    cases b
    · exact wf
    · exact ⟨trivial,(Aux.wf_embed _).mpr (Numeral.wf ..)⟩
  refine complete_aux ⟨wf,we,NodeCert.cert_wf (varType_wf b) (fun _ => trivial)⟩ ?_
  intro D R H U σ h g
  have typed := (FragName.Templates.sat_cert (hp hi) (bundle H hi) U z σ
    (A := hole false) (p := U false) (fun _ _ => Iff.rfl)).mp h
  simp only [NodeCert.cert,Aux.sat_conj,Aux.sat_ex,Aux.sat,Aux.sat_embed,
    Form.eq,Str.atomic,set_self,set_other (by decide : 0 ≠ 2)]
  refine ⟨typed.1,?_⟩
  intro a ha
  obtain ⟨name,_,u⟩ := typed.2 a ha
  have nm := (isName.sat (words H hi) (set σ 0 a)).mpr name
  refine ⟨?_,u⟩
  cases b
  · exact nm
  · exact (Str.sat_conj ..).mpr ⟨nm,fun q => g a ha ((Aux.sat_embed ..).mpr q)⟩

theorem project_stable (hi : 1 ≤ i) (b z : Bool) :
    ∃ xs : List Nat, ∀ W, (∀ j ∈ xs, j ≠ 0 → j ∈ W) →
      FragCalc.Stable (T i).allowed (T i).axioms (project b z (FragName.Templates.arg (prev W false))) := by
  obtain ⟨xs,h⟩ := FragCalc.stable_template (project_raw hi b z) 0
  refine ⟨xs,?_⟩
  intro W f
  have eq : (project b z (hole false)).subst (pass W 0) = project b z (FragName.Templates.arg (prev W false)) := by
    cases b <;> cases z <;> simp only [project,extra,cert,zeroTest,NodeCert.cert,
      conj,ex,Form.eq,subst_embed,subst,if_true,Bool.false_eq_true,if_false] <;> rfl
  exact eq ▸ h W f

def projected (W : List Nat) (z b : Bool) := project b z (FragName.Templates.arg (prev W false))

theorem projection (hi : 1 ≤ i) :
    ∃ xs : List Nat, ∀ W, (∀ j ∈ xs, j ≠ 0 → j ∈ W) →
      ∃ k, ∀ z b, Fixed (hp hi) (projected W z b) k := by
  obtain ⟨p,hp⟩ := project_stable hi false false
  obtain ⟨q,hq⟩ := project_stable hi false true
  obtain ⟨r,hr⟩ := project_stable hi true false
  obtain ⟨s,hs⟩ := project_stable hi true true
  refine ⟨(p++q)++(r++s),?_⟩
  intro W f
  apply fixed_bound
  intro z b
  cases b <;> cases z
  · exact hp W (fun j hj => f j (by simp [hj]))
  · exact hq W (fun j hj => f j (by simp [hj]))
  · exact hr W (fun j hj => f j (by simp [hj]))
  · exact hs W (fun j hj => f j (by simp [hj]))

def auxLine (hi : 1 ≤ i) (H : R.Models i) (b z : Bool) (x : H.ring.Word) :=
  if b then deny (m := bundle H hi) (hp hi) 1 x
  else FragName.Templates.line (m := bundle H hi) (hp hi) z x

theorem print_aux (H : R.Models i) (hi : 1 ≤ i) (b z : Bool)
    (f : Bool → H.ring.Word) (A : F) :
    Model.print (m := bundle H hi) (hp hi) f (extra b z (FragName.Templates.arg A)) =
      auxLine hi H b z (Model.print (m := bundle H hi) (hp hi) f A) := by
  cases b
  · exact print_line (hp hi) _ _ _
  · simp only [auxLine,extra,if_true,deny,FragName.Templates.arg,Logic.atVar,fol,
      Model.print,Model.print_embed]

theorem project_step {z b : Bool} {k j : Nat}
    (step : Fixed (hp hi) (projected W z b) k)
    (h : graph W (words H hi) v x)
    (hn : Proof (hp hi) (grammar H hi) (power H.ring v.scale C)
      (FragName.Templates.line (m := bundle H hi) (hp hi) z x))
    (he : Proof (hp hi) (grammar H hi) (power H.ring v.scale j) (auxLine hi H b z x)) :
    let l := (budget W+1)*k
    let B := C+(l+l)
    Proof (hp hi) (grammar H hi) (power H.ring v.scale (j+(B+B)))
      (FragNode.line (m := bundle H hi) (hp hi) (varType b) x) := by
  obtain ⟨y,d,rfl⟩ := unwrapped h
  obtain ⟨hv,ok,le⟩ := FragName.Templates.Describes.out d
  have c := closed H hi FragU.cleanLength (length_meaning H hi)
  have p := step.apply c hv ok ok le le
  rw [projected,project,Model.print,Model.print,print_line,print_aux H hi,FragName.Templates.arg,line_print,print_prev] at p
  have on := ok.wrap c W
  have oe : Ok (hp hi) (grammar H hi)
      (auxLine hi H b z (wrap (m := bundle H hi) (hp hi) W y)) := by
    cases b
    · exact on.line c _
    · exact ok_print c (fun _ => on) _
  have oq : Ok (hp hi) (grammar H hi)
      (FragNode.line (m := bundle H hi) (hp hi) (varType b)
        (wrap (m := bundle H hi) (hp hi) W y)) := ok_print c (fun _ => on) _
  have pr := (p.mp hn (oe.imp c oq)).mp he oq
  simp only [power_add] at pr ⊢
  exact pr

def Typed (hi : 1 ≤ i) (W : List Nat) (K : Nat) : Prop :=
  ∀ {D : Type} {R : Ops D} {H : R.Models i} {v x : H.ring.Word},
    graph W (words H hi) v x → ∀ b : Bool, (b → v ≠ H.ring.word (varWord 1)) →
      Proof (hp hi) (grammar H hi) (power H.ring v.scale K)
        (FragNode.line (m := bundle H hi) (hp hi) (varType b) x)

theorem typed {j k : Nat} (certs : Certificates (hp hi) i hi W C)
    (fixed : FragCheck.GuardBridge.Test hi FragU.cleanLength W 1 j)
    (f : ∀ z b, Fixed (hp hi) (projected W z b) k) :
    ∃ K, Typed hi W K := by
  let l := (budget W+1)*k
  let B := C+(l+l)
  refine ⟨(C+j)+(B+B),?_⟩
  intro D R H v x h b hb
  obtain ⟨z,hz⟩ := flag_exists (m := bundle H hi) v
  have hn := graph_cert certs h hz
  refine project_step (j := C+j) (f z b) h hn ?_
  cases b
  · exact hn.mono (power_le_power (m := bundle H hi) v (Nat.le_add_right _ _))
  · exact ((graph_test fixed h).2 (hb rfl)).mono (power_le_power (m := bundle H hi) v (Nat.le_add_left _ _))

theorem table_blocks (hi : 1 ≤ i) :
    ∃ xs : List Nat, ∀ W, 0 ∉ W → (∀ j ∈ xs, j ≠ 0 → j ∈ W) →
      ∃ C E J K B, Certificates (hp hi) i hi W C ∧ Separation (hp hi) i hi W E ∧
        FragCheck.GuardBridge.Test hi FragU.cleanLength W 0 J ∧
        FragCheck.GuardBridge.Test hi FragU.cleanLength W 1 K ∧ Typed hi W B := by
  obtain ⟨xs,h⟩ := distinguished hi FragU.cleanLength
  obtain ⟨ys,p⟩ := projection hi
  refine ⟨xs++ys,?_⟩
  intro W hw g
  obtain ⟨C,E,J,K,c,e,u,v⟩ := h W hw (fun j hj => g j (List.mem_append_left _ hj))
  obtain ⟨k,f⟩ := p W (fun j hj => g j (List.mem_append_right _ hj))
  obtain ⟨B,a⟩ := typed c v f
  exact ⟨C,E,J,K,B,c,e,u,v,a⟩

theorem Typed.available (c : Typed hi W C)
    (h : graph W (words H hi) v x) {b : Bool} (hb : b → v ≠ H.ring.word (varWord 1))
    (lv : R.le v.scale (FragModal.Replay.weight (bundle H hi) a)) (lk : C ≤ K) :
    Available (hp hi) (table H hi) K q a
      (FragNode.line (m := bundle H hi) (hp hi) (varType b) x) :=
  (c h b hb).available lv lk

def named (b : Bool) : FragNode.Test :=
  fun m v => v.isName ∧ (b → v ≠ m.R.word (varWord 1))

def judge (b : Bool) : Graph [0] (coded (named b)) where
  body := varType b
  wf := varType_wf b
  fresh j hj := by
    cases b
    · exact isName.fresh _ hj
    · exact ⟨isName.fresh _ hj,Numeral.fresh _ (by simpa using hj)⟩
  sat m σ := by
    cases b
    · simp [varType,isName.sat,coded,named]
    · simp only [varType,if_true,Str.sat_conj,isName.sat,coded,named,Str.sat,numeral,
        m.R.toStandard.num_iff,← m.R.word_code]
      constructor
      · rintro ⟨⟨v,hv,hn⟩,ne⟩
        exact ⟨v,hv,hn,fun _ e => ne (hv.symm.trans (congrArg _ e))⟩
      · rintro ⟨v,hv,hn,ne⟩
        exact ⟨⟨v,hv,hn⟩,fun e => ne trivial (FragWord.Word.code_inj m.ind (hv.trans e))⟩

theorem input_data (c : Typed hi W C) {t : H.ring.Word}
    (h : Layout.input (m := words H hi) (graph W (words H hi)) t false v x)
    {b : Bool} (hn : named b (words H hi) v)
    (lv : R.le v.scale (FragModal.Replay.weight (bundle H hi) a)) (lk : C ≤ K) :
    ∃ y : H.ring.Word, FragScan.Grammar.tallies.form (words H hi) y ∧
      (stream H hi).clean y ∧ R.le y.scale (power H.ring (Replay.weight (bundle H hi) a) (cost W)) ∧
      x = wrap (m := bundle H hi) (hp hi) W y ∧
      Available (hp hi) (table H hi) K q a
        (FragNode.line (m := bundle H hi) (hp hi) (varType b) x) := by
  obtain ⟨y,d,e⟩ := unwrapped h
  obtain ⟨_,ok,le⟩ := FragName.Templates.Describes.out d
  refine ⟨y,ok.1,ok.2,?_,e,c.available h hn.2 lv lk⟩
  exact H.ring.trans le (H.ring.trans
    (power_le_power (m := bundle H hi) v (show budget W ≤ cost W from Nat.le_add_left _ _))
    (power_mono (R := H.ring) lv _))

end
end SIT.FragNode.Names

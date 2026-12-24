import Bridge.BuildLayout

/-!
# Local correctness of a description row

All lengths below count literal tokens. Each constructor has one header,
one fixed prefix for each argument, and one printed copy of that argument.
-/
namespace SIT.Sharp.Recast.Build
open Words Grammar
open FragNode (Layout)
noncomputable section
variable {m : World} {N T : Map m} {L : Layout} {C : Nat}
  {a b x y z : m.R.Word} {bs : List Bool} {d : Tok}

def Bounded (C : Nat) (x y : m.R.Word) :=
  m.M.le (m.h.size y) (m.R.mulFn (m.R.emb C) (m.h.size x))

def Names (N : Map m) (C : Nat) (x : m.R.Word) :=
  ∀ u : m.R.Word, u.isName → m.M.le (m.h.size u) (m.h.size x) → ∃ v, N u v ∧ Bounded C u v

def Ready (T : Map m) (C : Nat) (x : m.R.Word) :=
  tallies.form m x ∧ ∃ y, T x y ∧ Bounded C x y

def Functional (T : Map m) := ∀ {a b c}, T a b → T a c → b=c

theorem pieces (L : Layout) (hN : Names N C x) (d : Tok)
    (h : Args (Ready T (L.cost C)) bs x) :
    ∃ y, parts L N T d bs x y ∧
      m.M.le (m.h.size y) (m.R.addFn (m.R.emb (L.overhead d bs))
        (m.R.mulFn (m.R.emb (L.cost C)) (m.h.size x))) := by
  induction bs generalizing x with
  | nil =>
    cases (show x = _ from h)
    refine ⟨m.stream.empty,⟨rfl,rfl⟩,?_⟩
    rw [size_empty]
    exact m.R.least _
  | cons j bs ih =>
    obtain ⟨a,u,rfl,ha,hu⟩ := h
    obtain ⟨v,hv,hl⟩ := ih (fun x hx le => hN x hx
      (m.R.trans le (by rw [size_cat]; exact m.R.le_add_left ..))) hu
    have part : ∃ z, input N T j a z ∧ Bounded (L.cost C) a z := by
      cases j
      · obtain ⟨z,hz,hb⟩ := hN a ha (by rw [size_cat]; exact m.R.le_add_right ..)
        have le : C ≤ L.cost C := Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _)
        exact ⟨z,⟨ha,hz⟩,m.R.trans hb (m.R.mul_le_mul_right _ ((m.R.le ..).mpr le))⟩
      · obtain ⟨hf,z,hz,le⟩ := ha
        exact ⟨z,⟨hf,hz⟩,le⟩
    obtain ⟨z,hz,le⟩ := part
    refine ⟨_,⟨a,u,rfl,z,v,rfl,hz,hv⟩,?_⟩
    rw [size_cat,size_cat,size_cat,Layout.overhead,size_word,← m.R.add_emb,m.R.mul_add,
      m.R.add_assoc,← m.R.add_assoc _ (m.R.mulFn _ (m.h.size a)),m.R.add_comm (m.R.emb (L.overhead ..)),
      m.R.add_assoc _ _ (m.R.mulFn _ (m.h.size u))]
    exact m.R.add_le_add (m.R.refl _) (m.R.add_le_add le hl)

theorem build_node (hN : Names N C x) (hd : d ∈ formTags)
    (h : Args (Ready T (L.cost C)) (slots d) x) :
    ∃ z, node L N T (m.R.word [d] ⋄ x) z ∧ Bounded (L.cost C) (m.R.word [d] ⋄ x) z := by
  obtain ⟨v,hv,le⟩ := pieces L hN d h
  refine ⟨_,⟨d,hd,x,v,rfl,rfl,hv⟩,?_⟩
  unfold Bounded
  rw [size_cat,size_cat,size_word,size_token,m.R.mul_add,m.R.mul_one]
  apply m.R.trans (m.R.add_le_add (m.R.refl _) le)
  rw [← m.R.add_assoc,m.R.add_emb]
  have w := L.width_le C (d:=d) hd
  have e : FragScan.Grammar.slots d = slots d := by cases d <;> rfl
  unfold Layout.width at w
  rw [e] at w
  exact m.R.add_le_add ((m.R.le ..).mpr w) (m.R.refl _)

theorem ready_args (h : Args (tallies.form m) (slots d) x)
    (access : ∀ i a, Mark.child i (m.R.word [d] ⋄ x) a → Ready T C a) :
    Args (Ready T C) (slots d) x := by
  cases d
  case imp | iff =>
    obtain ⟨u,_,rfl,hu,v,_,rfl,hv,he⟩ := h
    cases (show _ = m.stream.empty from he)
    rw [rightId] at access ⊢
    refine Args.pair (i := true) (j := true) (access false u ?_) (access true v ?_)
    all_goals first | exact Mark.imp_child hu hv _ | exact Mark.iff_child hu hv _
  case neg =>
    obtain ⟨u,_,rfl,hu,he⟩ := h
    cases (show _ = m.stream.empty from he)
    rw [rightId] at access ⊢
    exact Args.single (i := true) (access false u
      (Mark.neg_child hu))
  case all =>
    obtain ⟨v,_,rfl,hv,u,_,rfl,hu,he⟩ := h
    cases (show _ = m.stream.empty from he)
    rw [rightId] at access ⊢
    exact Args.pair (i := false) (j := true) hv (access false u
      (Mark.all_child hv hu))
  case bd =>
    obtain ⟨v,_,rfl,hv,w,_,rfl,hw,u,_,rfl,hu,he⟩ := h
    cases (show _ = m.stream.empty from he)
    rw [rightId] at access ⊢
    exact Args.triple (i := false) (j := false) (k := true) hv hw (access false u
      (Mark.bd_child hv hw
        hu))
  all_goals simpa only [slots,Args,Bool.false_eq_true,if_false] using h

theorem build_node_of_form (hN : Names N C a) (hf : tallies.form m a)
    (access : ∀ i b, Mark.child i a b → Ready T (L.cost C) b) :
    ∃ z, node L N T a z ∧ Bounded (L.cost C) a z := by
  obtain ⟨d,hd,x,rfl,hx⟩ := hf.out
  exact build_node (fun u e l => hN u e
    (m.R.trans l (by rw [size_cat]; exact m.R.le_add_left ..))) hd (ready_args hx access)

theorem parts_unique (n : Functional N) (t : Functional T) (h : parts L N T d bs x y)
    (g : parts L N T d bs x z) : y=z := by
  induction bs generalizing x y z with
  | nil => exact h.2.trans g.2.symm
  | cons i bs ih =>
    obtain ⟨a,u,rfl,w,v,rfl,p,f⟩ := h
    obtain ⟨b,r,e,c,l,rfl,q,g⟩ := g
    have e' : a=b ∧ u=r := by
      cases i
      · exact FragWord.Word.name_prefix m.ind p.1 q.1 e
      · exact p.1.prefix q.1 e
    obtain ⟨rfl,rfl⟩ := e'
    have eq : w=c := by
      cases i
      · exact n p.2 q.2
      · exact t p.2 q.2
    rw [eq,ih f g]

theorem node_unique (n : Functional N) (t : Functional T) : Functional (node L N T) := by
  rintro a x y ⟨d,_,u,v,rfl,rfl,h⟩ ⟨e,_,w,z,eq,rfl,g⟩
  obtain ⟨ed,rfl⟩ := FragWord.Word.same_cut m.ind eq rfl
  cases (List.cons.inj (m.R.word_inj ed)).1
  rw [parts_unique (N:=N) (T:=T) (L:=L) (d:=d) (bs:=slots d) n t h g]

theorem build (M : m.R.Word → Prop) (hN : Names N C a) (hf : tallies.form m a)
    (access : M a → ∀ i b, Mark.child i a b → Ready T (L.cost C) b) :
    ∃ z, body L N T M a z ∧ Bounded (L.cost C) a z := by
  by_cases e : M a
  · obtain ⟨z,h,b⟩ := build_node_of_form hN hf (access e)
    exact ⟨z,Or.inl ⟨e,h⟩,b⟩
  refine ⟨_,Or.inr ⟨e,rfl⟩,?_⟩
  unfold Bounded
  rw [size_word,word_length]
  have le : L.fallback.len ≤ L.cost C := Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)
  obtain ⟨d,_,x,rfl,_⟩ := hf.out
  rw [size_cat,size_token,m.R.mul_add,m.R.mul_one]
  exact m.R.trans ((m.R.le ..).mpr le) (m.R.le_add_right ..)

theorem body_unique (M : m.R.Word → Prop) (n : Functional N) (t : Functional T) :
    Functional (body L N T M) := by
  intro a x y h g
  rcases h with ⟨e,h⟩|⟨e,rfl⟩ <;> rcases g with ⟨f,g⟩|⟨f,rfl⟩
  · exact node_unique (L:=L) (N:=N) (T:=T) n t h g
  · exact (f e).elim
  · exact (e f).elim
  · rfl
end
end SIT.Sharp.Recast.Build

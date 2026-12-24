import Bridge.BindTree

/-! # Equation premises for recognition of a fully inspected guard -/
namespace SIT.Sharp.Recast.Node.Bind
variable [View]
open Form Words FragLengthGraph
open Syntax.GuardTests (Active)
noncomputable section

abbrev P := Option (Option Tree)
abbrev F := Form P
def key (t : Tree) : P := some (some t)
def body : P := none
def tailKey : P := some none
def binderKey := key (.input 0)
abbrev ActiveTest := Graph [0] (coded fun _ => Active)

def literal (k : P) (w : List Tok) : F :=
  all 0 (imp (hole k 0) (Numeral.num 0 (pack w)).embed)

def aside (j : Nat) : F :=
  all 0 (imp (hole (key (.input j)) 0) (neg (hole binderKey 0)))

def equation (act : ActiveTest) : Tree → F
  | .input j => NodeCert.cert act.body (hole (key (.input j)))
  | .lit j => literal (key (.lit j)) (varWord j)
  | .fixed B => literal (key (.fixed B)) (word B)
  | .one d t => eq1 d (key (.one d t)) (key t)
  | .two d t u => eq2 d (key (.two d t u)) (key t) (key u)
  | .three d t u v => eq3 d (key (.three d t u v)) (key t) (key u) (key v)

def Tree.nodes : Tree → List Tree
  | .one d t => .one d t :: t.nodes
  | .two d t u => .two d t u :: (t.nodes ++ u.nodes)
  | .three d t u v => .three d t u v :: (t.nodes ++ u.nodes ++ v.nodes)
  | t => [t]

def inputs (t : Tree) : List F :=
  [Field.active.atLetter binderKey,
   Field.formula.atLetter tailKey,
   Field.matrix.atLetter body,
   eq2 .imp tailKey (key t) body] ++
  (t.used.filter (· != 0)).map aside ++
  t.nodes.map (equation Field.active.judge)

def raw : F := raw2 .all binderKey tailKey
def target : F := Field.matrix.fact raw
def assumptions (W : List Nat) (t : Tree) :=
  (inputs t).map (·.subst (SIT.pass W 0))
def output (W : List Nat) := Field.matrix.fact (wrapped W raw)
end
end SIT.Sharp.Recast.Node.Bind

/-! # Extracting a literal guard word from the fixed equation premises -/
namespace SIT.Sharp.Recast.Node.Bind
variable [View]
open Form Semantics Words  Syntax.GuardTests

noncomputable section
variable {m : Outside} {U : P → m.D → Prop} {σ : Val m.D} {t : Tree} {act : ActiveTest}
    {v w x y : m.J.R.Word} {ρ : Nat → m.J.R.Word}

private def indexOpt (α : Type) [Aux.Index α] : Aux.Index (Option α) where
  number
    | none => 0
    | some a => Aux.Index.number a + 1
  inj := by
    intro a b
    cases a <;> cases b <;> simp
    exact Aux.Index.inj

instance : Aux.Index P := by
  letI := indexOpt Tree
  exact indexOpt (Option Tree)

theorem raw1_sat (d : Tok) (j : P) :
    Aux.sat m.M U σ (raw1 d j) ↔ ∃ a : m.J.R.Word,
      (m.v (m.J.R.word [d] ⋄ a).code) = σ 0 ∧ U j (m.v a.code) := by
  simp only [raw1,Aux.sat_ex,Aux.sat_conj,Aux.sat_embed,(ctor1 d).sat m,G1,set_self,
    set_other (by decide : 0 ≠ 2)]
  exact ⟨fun ⟨_,⟨a,rfl,e⟩,ha⟩ => ⟨a,e,ha⟩,fun ⟨a,e,ha⟩ => ⟨_,⟨a,rfl,e⟩,ha⟩⟩

theorem raw2_sat (d : Tok) (j k : P) :
    Aux.sat m.M U σ (raw2 d j k) ↔ ∃ a b : m.J.R.Word,
      (m.v (m.J.R.word [d] ⋄ a ⋄ b).code) = σ 0 ∧ U j (m.v a.code) ∧ U k (m.v b.code) := by
  simp only [raw2,Aux.sat_ex,Aux.sat_conj,Aux.sat_embed,(ctor d).sat m,G2,set_self,
    set_other (by decide : 0 ≠ 2),set_other (by decide : 0 ≠ 3),set_other (by decide : 2 ≠ 3)]
  exact ⟨fun ⟨_,_,⟨a,b,rfl,rfl,e⟩,ha,hb⟩ => ⟨a,b,e,ha,hb⟩,
    fun ⟨a,b,e,ha,hb⟩ => ⟨_,_,⟨a,b,rfl,rfl,e⟩,ha,hb⟩⟩

theorem raw3_sat (d : Tok) (j k l : P) :
    Aux.sat m.M U σ (raw3 d j k l) ↔ ∃ a b c : m.J.R.Word,
      (m.v (m.J.R.word [d] ⋄ a ⋄ b ⋄ c).code) = σ 0 ∧ U j (m.v a.code) ∧ U k (m.v b.code) ∧ U l (m.v c.code) := by
  simp only [raw3,Aux.sat_ex,Aux.sat_conj,Aux.sat_embed,(ctor3 d).sat m,G3,set_self,
    set_other (by decide : 0 ≠ 2),set_other (by decide : 0 ≠ 3),set_other (by decide : 2 ≠ 3),
    set_other (by decide : 0 ≠ 4),set_other (by decide : 2 ≠ 4),set_other (by decide : 3 ≠ 4)]
  exact ⟨fun ⟨_,_,_,⟨a,b,c,rfl,rfl,rfl,e⟩,ha,hb,hc⟩ => ⟨a,b,c,e,ha,hb,hc⟩,
    fun ⟨a,b,c,e,ha,hb,hc⟩ => ⟨_,_,_,⟨a,b,c,rfl,rfl,rfl,e⟩,ha,hb,hc⟩⟩

theorem literal_sat {j : P} {s : List Tok} (h : Aux.sat m.M U σ (literal j s))
    (hv : U j (m.v v.code)) : v = m.J.R.word s := by
  have g := (Aux.sat_embed ..).mp (h (m.v v.code) hv)
  rw [m.num_iff,set_self,← m.J.R.word_code] at g
  exact m.winj g

private theorem litNode {s : List Tok}
    (h : equation act t = literal (key t) s) (e : t.eval ρ = m.J.R.word s)
    (ht : t ∈ t.nodes)
    (he : ∀ u ∈ t.nodes, Aux.sat m.M U σ (equation act u)) (hv : U (key t) (m.v v.code)) :
    v = t.eval ρ := by
  have k := he t ht
  rw [h] at k
  exact (literal_sat k hv).trans e.symm

theorem recover (he : ∀ u ∈ t.nodes, Aux.sat m.M U σ (equation act u))
    (env : ∀ j ∈ t.used, ∀ a, U (key (.input j)) a ↔ a = (m.v (ρ j).code))
    (hv : U (key t) (m.v v.code)) : v = t.eval ρ := by
  induction t generalizing v with
  | input j => exact m.winj ((env j (by simp [Tree.used]) _).mp hv)
  | lit j => exact literal_sat (j := key (.lit j)) (s := varWord j) (he (.lit j) (by simp [Tree.nodes])) hv
  | fixed B =>
    exact litNode (s := word B) (ρ := ρ) rfl rfl
      (List.mem_singleton.mpr rfl) he hv
  | one d a ih =>
    have h := he _ (List.mem_cons_self ..)
    obtain ⟨x,e,hx⟩ := (raw1_sat (m := m) d _).mp (h (m.v v.code) hv)
    rw [ih (fun s hs => he s (List.mem_cons_of_mem _ hs)) env hx] at e
    exact m.winj e.symm
  | two d a b ih jh =>
    have h := he _ (List.mem_cons_self ..)
    obtain ⟨x,y,e,hx,hy⟩ := (raw2_sat (m := m) d _ _).mp (h (m.v v.code) hv)
    simp only [Tree.nodes,List.mem_cons,List.mem_append] at he
    simp only [Tree.used,List.mem_append] at env
    rw [ih (fun s hs => he s (.inr (.inl hs))) (fun j hj => env j (.inl hj)) hx,
      jh (fun s hs => he s (.inr (.inr hs))) (fun j hj => env j (.inr hj)) hy] at e
    exact m.winj e.symm
  | three d a b c ih jh kh =>
    have h := he _ (List.mem_cons_self ..)
    obtain ⟨x,y,z,e,hx,hy,hz⟩ := (raw3_sat (m := m) d _ _ _).mp (h (m.v v.code) hv)
    simp only [Tree.nodes,List.mem_cons,List.mem_append] at he
    simp only [Tree.used,List.mem_append] at env
    rw [ih (fun s hs => he s (.inr (.inl (.inl hs)))) (fun j hj => env j (.inl (.inl hj))) hx,
      jh (fun s hs => he s (.inr (.inl (.inr hs)))) (fun j hj => env j (.inl (.inr hj))) hy,
      kh (fun s hs => he s (.inr (.inr hs))) (fun j hj => env j (.inr hj)) hz] at e
    exact m.winj e.symm

omit [View] in
private theorem input_mem {j : Nat} (hj : j ∈ t.used) :
    Tree.input j ∈ t.nodes := by
  induction t with
  | lit | fixed => simp [Tree.used] at hj
  | input => simpa [Tree.used,Tree.nodes] using hj
  | one d t ih => exact List.mem_cons_of_mem _ (ih hj)
  | two d t u ih jh =>
    apply List.mem_cons_of_mem
    exact List.mem_append.mpr ((List.mem_append.mp hj).imp ih jh)
  | three d t u v ih jh kh =>
    apply List.mem_cons_of_mem
    exact List.mem_append.mpr ((List.mem_append.mp hj).imp
      (fun h => List.mem_append.mpr ((List.mem_append.mp h).imp ih jh)) kh)

theorem semantic_guard (ht : t ∈ patterns)
    (he : ∀ u ∈ t.nodes, Aux.sat m.M U σ (equation act u))
    (sep : ∀ j ∈ t.used, j ≠ 0 → Aux.sat m.M U σ (aside j))
    (hx : Active x) (ex : ∀ a, U binderKey a ↔ a = (m.v x.code))
    (hg : U (key t) (m.v v.code)) : Syntax.Guard FragLengthGraph.lengthF x v := by
  have a (j : Nat) : ∃ w : m.J.R.Word, Active w ∧
      (j = 0 → w = x) ∧ (j ∈ t.used → ∀ n, U (key (.input j)) n ↔ n = (m.v w.code)) := by
    by_cases e : j = 0
    · subst j; exact ⟨x,hx,fun _ => rfl,fun _ => ex⟩
    by_cases h : j ∈ t.used
    · have u := he _ (input_mem h)
      obtain ⟨y,hy,ey⟩ := State.extract ((sat_cert (m := m) U σ act
        (A := hole (key (.input j))) (p := U (key (.input j))) (fun _ _ => Iff.rfl)).mp u)
      exact ⟨y,hy,fun f => (e f).elim,fun _ => ey⟩
    · exact ⟨x,hx,fun _ => rfl,fun f => (h f).elim⟩
  let ρ (j) := Classical.choose (a j)
  have spec (j) := Classical.choose_spec (a j)
  have e : ρ 0 = x := (spec 0).2.1 rfl
  have env (j) (h : j ∈ t.used) : ∀ n, U (key (.input j)) n ↔ n = (m.v (ρ j).code) :=
    (spec j).2.2 h
  refine guard_iff.mpr ⟨t,ht,ρ,e,⟨(spec 0).1,?_⟩,recover he env hg⟩
  intro j hj ne
  refine ⟨(spec j).1,?_⟩
  intro bad
  exact sep j hj ne (m.v (ρ j).code) ((env j hj _).mpr rfl)
    ((ex _).mpr (congrArg (fun y : m.J.R.Word => (m.v y.code)) (bad.trans e)))
end
end SIT.Sharp.Recast.Node.Bind

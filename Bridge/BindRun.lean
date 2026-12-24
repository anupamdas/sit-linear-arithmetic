import Bridge.BindProof
import Bridge.NodeBatch
import Bridge.NameTemplates

/-!
# One standard literal extension for each guarded universal

Constructor equations and fixed literals are printed here. The only
logical prerequisites on the prefix are the child certificates,
active name certificates and inequalities from the name library.
-/
namespace SIT.Sharp.Recast.Node.Bind
variable [View]
open Form Semantics Words Syntax
open Names (wrappedWord separated)
noncomputable section
variable {W : List Nat} {m : World} {t : Tree} {f : P → m.R.Word} {q : m.R.Word}

def atKey (W : List Nat) (f : P → m.R.Word) (i : P) := wrappedWord W (f i)
def atNode (W : List Nat) (f : P → m.R.Word) (A : F) := printed f (wrapped W A)

def localFact (W : List Nat) (f : P → m.R.Word) (q : m.R.Word) : Tree → Prop
  | .input j => m.stream.member q (Field.active.line (atKey W f (key (.input j))))
  | .lit j => atKey W f (key (.lit j)) = m.R.word (word (ref W j))
  | .fixed B => atKey W f (key (.fixed B)) = m.R.word (word (desc W B))
  | .one d a => atKey W f (key (.one d a)) = atNode W f (raw1 d (key a))
  | .two d a b => atKey W f (key (.two d a b)) = atNode W f (raw2 d (key a) (key b))
  | .three d a b c =>
    atKey W f (key (.three d a b c)) = atNode W f (raw3 d (key a) (key b) (key c))

def requires (W : List Nat) (t : Tree) : Goal P := fun m f q =>
  m.stream.member q (Field.active.line (atKey W f binderKey)) ∧
  m.stream.member q (Field.formula.line (atKey W f tailKey)) ∧
  m.stream.member q (Field.matrix.line (atKey W f body)) ∧
  atKey W f tailKey = atNode W f (raw2 .imp (key t) body) ∧
  (∀ j ∈ t.used, j ≠ 0 → m.stream.member q
    (separated (atKey W f (key (.input j))) (atKey W f binderKey))) ∧
  ∀ u ∈ t.nodes, localFact W f q u

theorem grows : Growing (requires W t) := by
  rintro m f q r ⟨a,b,c,e,s,k⟩
  refine ⟨m.stream.member_left a,m.stream.member_left b,m.stream.member_left c,e,
    fun j hj ne => m.stream.member_left (s j hj ne),?_⟩
  intro u hu
  cases u with
  | input j => exact m.stream.member_left (k _ hu)
  | _ => exact k _ hu

def request (W : List Nat) (A : F) : Target P :=
  fun _ f => printed f (A.subst (SIT.pass W 0))

private theorem read (k : Field) (i : P)
    (h : ∀ (m : World) (f : P → m.R.Word) q, requires W t m f q →
      m.stream.member q (k.line (atKey W f i))) :
    Supplies (requires W t) (request W (k.atLetter i)) := by
  apply Supplies.prior
  intro m q f g
  rw [request,Field.sub,Field.print]
  have eq : printed f ((fol P).prefix W (hole i 0)) = atKey W f i :=
    print_wrap (m := m.target) hasWords W f _
  rw [eq]
  exact h m f q g

def identifies (D : Fm) (s : List Tok) := all 0 (imp D (Numeral.num 0 (pack s)))

private theorem identify (D : Fm) (s : List Tok) (i : P)
    (h : Describes D s)
    (e : ∀ (m : World) (f : P → m.R.Word) q, requires W t m f q →
      atKey W f i = m.R.word (word D)) :
    Supplies (requires W t) (request W (literal i s)) := by
  have g : Source (identifies D s) := by
    refine (equivalent (A := identifies D s) ⟨h.1,Numeral.wf ..⟩).mpr ?_
    intro n σ
    simp only [identifies,Str.sat,h.2 n,n.num_iff,n.J.R.word_code]
    exact fun _ w => w
  apply Supplies.fixed g
  intro m q f v
  unfold request literal printed
  rw [subst,subst,subst,subst_embed,FragModal.Model.print,FragModal.Model.print,print_pass hasWords,
    FragModal.Model.print_embed]
  change m.R.word [.all] ⋄ m.R.word (varWord 0) ⋄ m.R.word [.imp] ⋄
    atKey W f i ⋄ m.R.word (word (Numeral.num 0 (pack s))) = _
  rw [e m f q v]
  symm
  simp only [identifies,word]
  rw [MatrixScan.cons_eq m .all,MatrixScan.append_eq m (varWord 0),
      MatrixScan.cons_eq m .imp,MatrixScan.append_eq]

theorem local_supply (hw : 0 ∉ W) (u : Tree) (hu : u ∈ t.nodes) :
    Supplies (requires W t) (request W (equation Field.active.judge u)) := by
  have fact (m : World) (f : P → m.R.Word) (q) (g : requires W t m f q) :=
    g.2.2.2.2.2 u hu
  cases u with
  | input j => exact read .active (key (.input j)) fact
  | lit j => exact identify _ _ _ (describes_ref hw j) fact
  | fixed B => exact identify _ _ _ (desc_word hw B) fact
  | one d a =>
    exact Supplies.forward (W := W) (i := key (.one d a)) (A := raw1 d (key a))
      (fun m q f g => fact m f q g)
  | two d a b =>
    exact Supplies.forward (W := W) (i := key (.two d a b))
      (A := raw2 d (key a) (key b)) (fun m q f g => fact m f q g)
  | three d a b c =>
    exact Supplies.forward (W := W) (i := key (.three d a b c))
      (A := raw3 d (key a) (key b) (key c)) (fun m q f g => fact m f q g)

theorem supply (hw : 0 ∉ W) (A : F) (h : A ∈ inputs t) :
    Supplies (requires W t) (request W A) := by
  simp only [inputs,List.mem_append,List.mem_cons,List.mem_map,List.not_mem_nil,or_false] at h
  rcases h with ((rfl|rfl|rfl|rfl)|⟨j,hj,rfl⟩)|⟨u,hu,rfl⟩
  · exact read _ _ (fun _ _ _ h => h.1)
  · exact read _ _ (fun _ _ _ h => h.2.1)
  · exact read _ _ (fun _ _ _ h => h.2.2.1)
  · exact Supplies.forward (W := W) (i := tailKey) (A := raw2 .imp (key t) body)
      (fun _ _ _ h => h.2.2.2.1)
  · apply Supplies.prior
    intro m q f g
    obtain ⟨mem,ne⟩ := List.mem_filter.mp hj
    have k := g.2.2.2.2.1 _ mem (by simpa using ne)
    unfold request aside printed
    rw [subst,subst,subst,subst,subst,FragModal.Model.print,FragModal.Model.print,
      print_pass hasWords,FragModal.Model.print,print_pass hasWords]
    exact k
  · exact local_supply hw u hu

def extension (W : List Nat) (t : Tree) (ds : List F) :=
  ∀ (m : World) (q : m.R.Word) (f : P → m.R.Word), Good q →
    (∀ i, (exam m).form (f i)) → requires W t m f q →
    m.stream.accept (labels m) (q ⋄ block f ds) (Field.matrix.line (atNode W f raw))

theorem run (p : Programs W) (hw : 0 ∉ W) (ht : t ∈ patterns) :
    ∃ ds, extension W t ds := by
  obtain ⟨ds,g⟩ := Supplies.collect (inputs t) (request W) grows (supply hw)
  refine ⟨ds ++ p.rows t,?_⟩
  intro m q f h hf v
  obtain ⟨g',a⟩ := g m q f h hf v
  rw [block_append,← assoc]
  have e := p.correct t ht m _ f g' hf (fun i => (hf i).1.1.clean)
  rw [output,Field.print] at e
  apply e
  intro z hz
  obtain ⟨A,k,rfl⟩ := List.mem_map.mp hz
  exact a A k

end
end SIT.Sharp.Recast.Node.Bind

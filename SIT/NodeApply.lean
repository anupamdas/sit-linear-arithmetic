import SIT.NodeRate
import SIT.NodeCases
import SIT.NodeInput
import SIT.NameCompare

/-! Discharging the fixed templates at literal entries of an arbitrary
partial table. All children have smaller codes than the current key. -/
namespace SIT.NodeCert
open Form Semantics.RingOps Scan Words OrdinaryH WordReplay
open NameDescriptions (headers)
open NodeLayout (layout)
open Scan.Grammar (counts slots)
open Param (Model)
variable {m : Model} {W : List Nat} {s : Mode} {d : Tok} {q x : m.R.Word}
  {D R E : Nat} {f : Nat → m.R.Word}

def argWord (W : List Nat) (f : Nat → m.R.Word) (j : Nat) :=
  m.R.word (headers W) ⋄ f j

theorem print_fact (s : Mode) (i : Bool) (j : Nat) (W : List Nat) (f : Nat → m.R.Word) :
    Stable.print f ((fact (kind s i) j).subst (pass W 0)) =
      line (kind s i).formula (argWord W f j) := by
  rw [fact,cert_leaf]
  exact (line_print (kind s i).formula f ((fol Nat).prefix W (hole j 0))).trans
    (congrArg (line _) (NodeEquation.print_wrap W f (hole j 0)))

theorem print_apart (W : List Nat) (f : Nat → m.R.Word) :
    Stable.print f (apart.subst (pass W 0)) =
      NameTemplates.apartLine (argWord W f 0) (argWord W f 1) := by
  have h (j) : Stable.print f (pass W 0 j 0) = argWord W f j := NodeEquation.print_pass W f j
  rw [← h,← h]
  rfl

def Rates (W : List Nat) (D E : Nat) :=
  ∀ s d, Allowed s d →
    Stable.Rate (layout W).cost D E (translated W s d) (result W s d)

def Given (W : List Nat) (D : Nat) (q x : m.R.Word) (s : Mode) (f : Nat → m.R.Word)
    (i : Bool) (j : Nat) :=
  Available (labels m) D q x (line (kind s i).formula (argWord W f j))

theorem apply_rate (r : Rates W (D+R) E) (hd : Allowed s d) (hq : Good (labels m) q)
    (hf : ∀ i, counts.form m (f i))
    (hs : ∀ i, m.M.le (f i).scale (power m (ModelMark.weight m x) ((layout W).cost+1)))
    (h : ∀ ij ∈ (slots d).zipIdx, Given W D q x s f ij.1 ij.2)
    (g : d = .bd → s = .bounded →
      Available (labels m) R q x (NameTemplates.apartLine (argWord W f 0) (argWord W f 1))) :
    Emits (labels m) E q x (line (test s) (Stable.print f (NodeEquation.wrapped W (raw d)))) := by
  change Emits (labels m) E q x (line (formulaClass s).formula _)
  rw [← line_print]
  apply r s d hd hq hf hs
  intro B hb
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hb
  rcases List.mem_append.mp hp with ha | hn
  · obtain ⟨ij,hi,rfl⟩ := List.mem_map.mp ha
    rw [print_fact]
    exact fun v e f => (h ij hi v e f).raise (Nat.le_add_right ..)
  · by_cases he : d = .bd ∧ s = .bounded
    · have eq : p = apart := List.mem_singleton.mp (by rw [if_pos he] at hn; exact hn)
      rw [eq,print_apart]
      exact fun v e f => (g he.1 he.2 v e f).raise (Nat.le_add_left ..)
    rw [if_neg he] at hn
    contradiction

theorem right_le (a b : m.R.Word) : m.M.le b.scale (a ⋄ b).scale :=
  Word.right_le_cat_scale m.ind _ _
theorem left_le (a b : m.R.Word) : m.M.le a.scale (a ⋄ b).scale :=
  Word.left_le_cat_scale m.ind _ _

theorem handler1 (vc : VarCert.Case W D) (r : Rates W (D+R) E) : Handler1 W E := by
  intro m n k p t q a u s d i hd hi ht hq hc ha h
  obtain ⟨z,hz,sz,rfl,gz⟩ := input_data vc ht hc ha h (right_le (m.R.word [d]) a)
  have n1 : (slots d).length = 1 := by rw [hi]; rfl
  have h1 := apply_rate (f := fun _ => z) r hd hq (fun _ => hz) (fun _ => sz)
    (by
      intro ij hij
      rw [hi] at hij
      have e : ij = (i,0) := List.mem_singleton.mp hij
      subst ij; exact gz)
    (fun e => by subst d; simp [slots] at hi)
  rw [show raw d = NodeEquation.raw1 d 0 from by rw [raw,n1]; rfl,
    NodeEquation.print1 W _ _ n1] at h1
  exact h1

theorem handler2 (vc : VarCert.Case W D) (r : Rates W (D+R) E) : Handler2 W E := by
  intro m n k p t q a b u v s d i j hd hi ht hq hc ha h hb g
  have h0 := right_le (m.R.word [d]) (a ⋄ b)
  obtain ⟨z,hz,sz,rfl,gz⟩ := input_data vc ht hc ha h (m.R.trans (left_le a b) h0)
  obtain ⟨y,hy,sy,rfl,gy⟩ := input_data vc ht hc hb g (m.R.trans (right_le a b) h0)
  have n2 : (slots d).length = 2 := by rw [hi]; rfl
  let f : Nat → m.R.Word := fun l => if l = 0 then z else y
  have h2 := apply_rate (f := f) (x := m.R.word [d] ⋄ a ⋄ b) r hd hq
    (by intro l; unfold f; split <;> assumption)
    (by intro l; unfold f; split <;> assumption)
    (by
      intro ij hij
      rw [hi] at hij
      change ij ∈ [(i,0),(j,1)] at hij
      rcases List.mem_cons.mp hij with rfl|hij
      · exact gz
      cases List.mem_singleton.mp hij; exact gy)
    (fun e => by subst d; simp [slots] at hi)
  rw [show raw d = NodeEquation.raw2 d 0 1 from by rw [raw,n2]; rfl,
    NodeEquation.print2 W _ _ n2] at h2
  exact h2

theorem handler3 (vc : VarCert.Case W D) (sep : NameTemplates.Separation W R)
    (r : Rates W (D+R) E) : Handler3 W E := by
  intro m n k p t q a b c u v w s d i j l hd hi ht hq hc ha h hb g hc' e ne
  let x := m.R.word [d] ⋄ a ⋄ b ⋄ c
  have h0 := right_le (m.R.word [d]) (a ⋄ b ⋄ c)
  have la := m.R.trans (left_le a (b ⋄ c)) h0
  have lbc := m.R.trans (right_le a (b ⋄ c)) h0
  have lb := m.R.trans (left_le b c) lbc
  have lc := m.R.trans (right_le b c) lbc
  obtain ⟨z,hz,sz,rfl,gz⟩ := input_data vc ht hc ha h la
  obtain ⟨y,hy,sy,rfl,gy⟩ := input_data vc ht hc hb g lb
  obtain ⟨w,hw,sw,rfl,gw⟩ := input_data vc ht hc hc' e lc
  have n3 : (slots d).length = 3 := by rw [hi]; rfl
  let f : Nat → m.R.Word := fun t => if t = 0 then z else if t = 1 then y else w
  have h3 := apply_rate (f := f) (x := x) r hd hq
    (by intro t; unfold f; split; exact hz; split <;> assumption)
    (by intro t; unfold f; split; exact sz; split <;> assumption)
    (by
      intro ij hij
      rw [hi] at hij
      change ij ∈ [(i,0),(j,1),(l,2)] at hij
      rcases List.mem_cons.mp hij with rfl|hij
      · exact gz
      rcases List.mem_cons.mp hij with rfl|hij
      · exact gy
      cases List.mem_singleton.mp hij; exact gw)
    (by
      intro hbd hs
      have vals : i = false ∧ j = false := by
        rw [hbd] at hi; simp [slots] at hi; exact ⟨hi.1,hi.2.1⟩
      obtain ⟨rfl,rfl⟩ := vals
      obtain ⟨p,hp,acc⟩ := sep (m := m) (n := n) (v := a) (w := b)
        (x := argWord W f 0) (y := argWord W f 1) (u := x) ha hb (ne hs hbd) la lb
      exact Available.proof acc (m.R.trans hp (power_mono (left_le x (m.R.stream m.ind).sep) _)))
  rw [show raw d = NodeEquation.raw3 d 0 1 2 from by rw [raw,n3]; rfl,
    NodeEquation.print3 W _ _ n3] at h3
  exact h3

end SIT.NodeCert

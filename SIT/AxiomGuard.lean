import SIT.AxiomFamily
import SIT.AxiomSound
import SIT.AxiomLookup
import SIT.NameBlocks
import SIT.AxiomNodes
import SIT.NodeJoint

/-!
# Guard obligations for actual axiom lines

The name inequalities use the binary comparison proofs. Their budget
is charged to the containing input line, whose literal names are unary.
-/
namespace SIT.AxiomFrame.Scheme
open Form Scan Words Stable OrdinaryH WordReplay
open NameDescriptions (headers)
open Scan.Grammar (counts)
open Param (Model)
open NodeLayout (Data)
variable {s : Scheme} {m : Model} {W : List Nat} {A : Fm} {k C D V L : Nat}
    {p t q a : m.R.Word} {ρ f : Env m}

theorem guards (hg : s.good) (vc : VarCert.Case W V)
    (sp : NameTemplates.Separation W L) {h : Data W k A p t}
    (hn : s.sep ρ)
    (hs : ∀ i ∈ s.root.subs, Known h ρ f i ∧ m.M.le (i.eval ρ).scale (ModelMark.weight m a))
    (hv : V ≤ D) (hl : L ≤ D) :
    ∀ B ∈ s.ne.flatMap guard,
      Available (labels m) D q a (print f (B.subst (pass W 0))) := by
  intro B hb
  obtain ⟨r,hr,hb⟩ := List.mem_flatMap.mp hb
  obtain ⟨hx,hy⟩ := hg.2.2.2.1 r hr
  obtain ⟨kx,lx⟩ := hs _ hx
  obtain ⟨ky,ly⟩ := hs _ hy
  have nx : NodeCert.Named .plain m (ρ (.name r.1)) :=
    ⟨kx.2.2.1 (by simp [Term.flag]),by simp⟩
  have ny : NodeCert.Named .plain m (ρ (.name r.2)) :=
    ⟨ky.2.2.1 (by simp [Term.flag]),by simp⟩
  have dx : NameDescriptions.Describes W h.cap (ρ (.name r.1))
      (m.R.word (headers W) ⋄ f (.name r.1)) := kx.1
  have dy : NameDescriptions.Describes W h.cap (ρ (.name r.2))
      (m.R.word (headers W) ⋄ f (.name r.2)) := ky.1
  simp only [guard,List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with rfl|rfl|rfl
  · exact NameBlocks.typed vc dx nx lx hv
  · exact NameBlocks.typed vc dy ny ly hv
  · exact NameBlocks.split sp dx dy (hn r hr) lx ly hl

theorem printed {h : Data W k A p t} (hg : s.good) (hr : Known h ρ f s.root) :
    print f (s.star.subst (pass W 0)) = tableLift checker t (s.root.eval ρ) := by
  have e := hr.1
  rw [Term.hit,if_pos hg.2.1] at e
  rw [tableLift_hit _ h.checked.2.1 e,star,subst,subst,subst,subst_embed,print,print,
    print_embed,NodeEquation.print_pass]
  have hi : m.R.word [.all,.v,.imp] = m.R.word [.all] ⋄ m.R.word (varWord 0) ⋄ m.R.word [.imp] :=
    (m.R.word_append m.ind [.all] [.v,.imp]).trans
      (congrArg (Scan.join (m.R.word [.all])) (m.R.word_append m.ind [.v] [.imp]))
  simp only [liftWord,hi,assoc]

end SIT.AxiomFrame.Scheme

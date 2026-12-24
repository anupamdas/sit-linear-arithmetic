import SIT.NodeEntries
import SIT.AuxAttach
import SIT.CertDef

/-!
# Caching a major implication on the actual description table

There is no per-use copying of a long major premise. The formula
certificates for each child are read in the initial prefix, and the
lifted implication is already a member of the current prefix.
-/

namespace SIT.NodeLayout
open Semantics Scan Words OrdinaryH UniformB
open Scan.Grammar (counts)
open Param (Model)
open SIT.WordReplay
open Aux.Binary (premises result)

variable {W : List Nat} {k C D : Nat} {m : Model} {p t q u a b : m.R.Word} {A : Fm}

theorem Data.cache_cost (h : Data W k A p t)
    (ha : (m.R.stream m.ind).member p a) (hab : Inside a b) :
    m.M.le (read t a).scale (power m (ModelMark.weight m b) ((layout W).cost+1)) :=
  m.R.trans (h.read_cost ha)
    (m.R.trans (power_le_power a (Nat.le_succ _))
      (power_mono (hab.trans (Inside.left b (m.R.stream m.ind).sep)).le _))

theorem Data.cache (h : Data W k A p t)
    (rate : Stable.Rate (layout W).cost 0 C (premises W) (result W))
    (cert : NodeCert.Certified t q)
    (hi : (m.R.stream m.ind).member p (arrow (labels m) a b))
    (ha : (m.R.stream m.ind).member p a)
    (hb : (m.R.stream m.ind).member p b)
    (pref : Pref q u) (hu : Good (labels m) u)
    (major : (m.R.stream m.ind).member u (tableLift checker t (arrow (labels m) a b))) :
    Emits (labels m) C u (arrow (labels m) a b)
      (arrow (labels m) (tableLift checker t a) (tableLift checker t b)) := by
  exact Aux.Binary.invoke rate h (fun _ _ _ hit => cert _ _ hit _ (.inl rfl))
    hi ha hb pref hu major

def CacheCase (W : List Nat) (C : Nat) :=
  ∀ {m : Model} {k : Nat} {A : Fm} {p t q u a b : m.R.Word},
    Data W k A p t → NodeCert.Certified t q →
    (m.R.stream m.ind).member p (arrow (labels m) a b) →
    (m.R.stream m.ind).member p a → (m.R.stream m.ind).member p b →
    Pref q u → Good (labels m) u →
    (m.R.stream m.ind).member u (tableLift checker t (arrow (labels m) a b)) →
    Emits (labels m) C u (arrow (labels m) a b)
      (arrow (labels m) (tableLift checker t a) (tableLift checker t b))

theorem cache_rate :
    ∃ xs : List Nat, ∀ W : List Nat, (∀ i ∈ xs, i ≠ 0 → i ∈ W) → 0 ∉ W →
      ∃ C, CacheCase W C := by
  obtain ⟨xs,rate⟩ := Aux.Binary.rate
  refine ⟨xs,?_⟩
  intro W hw h0
  obtain ⟨C,r⟩ := rate W hw h0 (layout W).cost 0
  exact ⟨C,fun {_ _ _ _ _ _ _ _ _} h => h.cache r⟩

end SIT.NodeLayout

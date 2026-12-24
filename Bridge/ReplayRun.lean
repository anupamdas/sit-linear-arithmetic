import Bridge.ReplayPad
import SIT.SharpScript
import Bridge.DataRead
import Bridge.DataExact

/-!
# Constructing and checking the chronological proof from a sharp script

The sorted description data gives the sharp lift reader and identifies
the terminal description. The cell index, rank reader, and ordinary
output are attached before the induction that checks the replay.
-/
namespace SIT.Sharp.Recast.Padded
open Sharp.Padded
variable [View]
open FragDef Semantics Words
variable {m : World} {p b : m.R.Word} {Γ : Ctx m.D} {σ : Val m.D} {x : Γ.X}
    {W : List Nat} {A : Fm} {d k rate : Nat} {T : Script m}
    {split : m.R.Word → m.R.Word → m.D}

theorem Partition.run (u : Build.Data p d W)
    (h : Partition p b u.lifted rate T split) (layout : Layout m (offset rate p) T)
    (hx : Γ.sat σ x) (reader : Reader m Γ T)
    (hb : ValidPrefix b) (cost : m.O.le (m.h.size b) (m.O.mul (m.R.emb k) (m.O.len p.code)))
    (depth : A.len ≤ d) (last : m.stream.member p (m.R.word (word A))) :
    Chronological.Script p A W (k+rate) := by
  let z := FragModal.power m.R (m.R.addFn p.code (m.R.emb 2)) (2*rate)
  have bound : m.O.le (offset rate p) (m.O.mul (m.R.emb rate) (m.O.len p.code)) :=
    mul_l m.h _ (size_bound p)
  have cap := capacity m.h p.code rate
  have le : m.O.le (offset rate p) (m.O.len z) :=
    m.h.discrete.trans bound (m.h.discrete.trans (le_add m.h _ _) cap)
  have nz : m.O.len z ≠ m.O.zero := fun e => succ_not_le m.h cap
    (show m.O.le (m.O.len z) _ by rw [e]; exact m.h.discrete.least _)
  have hz := Num.param Γ m.O z
  have read : Reader m (Γ.addParam z) T := reader.lift (Γ.addExt z)
  apply u.withReaders (Ctx.addSat hx z)
  intro Δ r e τ y hy _ hr
  have hn : Num m.O Δ (fun _ => offset rate p) := (Num.emb m.h Δ rate).mul hr.input.size
  have hZ := hz.lift e
  have rd : Reader m Δ T := read.lift e
  apply withCompacted (m := m) (P := fun _ => Keep m z T) (F := fun _ => Token m z T)
    hy hZ hn (Keep.defn hZ rd) (Token.defn hZ rd) le nz (layout.digits z)
  intro Θ s g ν v hv _ out C ho hc c
  apply Ctx.withWord (H := m.h) hv b
  intro Ξ l t ω w hw hf
  have blocks := h.blocks (fun {_ _ _} => layout.slot le) c
  refine ⟨Ξ,ω,w,hw,u.lifted,b ⋄ out,_,_,u.reads (hr.lift (g.comp t)).get,
    located rate (WordDef.ofNum hf) (WordDef.ofNum (ho.lift t)) (hc.lift t),
    blocks,start rate c hb,?_,?_⟩
  · change Binary.lifted (u.term _) = _
    rw [u.term_eq (u.get_standard A depth last)]
  · rw [size_cat,m.h.add_eq,← m.h.mul_eq,← m.R.add_emb,m.R.add_mul,m.h.add_eq,
      m.h.mul_eq,m.h.mul_eq]
    exact m.h.discrete.trans (add_r m.h cost _) (add_l m.h _ (m.h.discrete.trans c.length bound))

end SIT.Sharp.Recast.Padded

import SIT.SharpNameCount
import SIT.SharpSlice

/-!
# Literal access to variable-width name descriptions

A digit contributes a fixed header, read from the low end, and the
initial body follows the last header. Offsets are computed by the two
counts of the lower bits. No rounding or padding is imposed on a header.
-/
namespace SIT.Sharp.Names
open FragBuss FragDef Semantics Words
noncomputable section

structure Layout where
  head : Bool → List Tok
  tail : List Tok

namespace Layout
variable {m : World} {z b r i k u v j a s x y p q : m.D} {d : Bool}
  {Γ : Ctx m.D} {S X Y : Fn Γ}

def span (L : Layout) (m : World) (u v : m.D) :=
  m.R.addFn (m.R.mulFn u (m.R.emb (L.head false).length))
    (m.R.mulFn v (m.R.emb (L.head true).length))

def Place (L : Layout) (m : World) (z b r i k a : m.D) : Prop :=
  ∃ u, Tally m.O false z b r i k u ∧ ∃ v, Tally m.O true z b r i k v ∧ L.span m u v = a

def Chunk (m : World) (ts : List Tok) (s x : m.D) : Prop :=
  ∃ j, m.O.le j (m.O.len (m.R.word ts).raw) ∧ m.R.addFn s j=x ∧ Bit m.O (m.R.word ts).raw j

def Piece (L : Layout) (m : World) (i k a x : m.D) : Prop :=
  (k = m.O.len i ∧ Chunk m L.tail (offset m a) x) ∨
    (¬m.O.le (m.O.len i) k ∧
      ((¬Bit m.O i k ∧ Chunk m (L.head false) (offset m a) x) ∨
       (Bit m.O i k ∧ Chunk m (L.head true) (offset m a) x)))

def Read (L : Layout) (m : World) (z b r i x : m.D) : Prop :=
  ∃ k, m.O.le k (m.O.len i) ∧ ∃ u, m.O.le u (m.O.len z) ∧
    Tally m.O false z b r i k u ∧ ∃ v, m.O.le v (m.O.len z) ∧
    Tally m.O true z b r i k v ∧ L.Piece m i k (L.span m u v) x

def Size (L : Layout) (m : World) (z b r i a : m.D) : Prop :=
  ∃ h, L.Place m z b r i (m.O.len i) h ∧ m.R.addFn h (m.R.emb L.tail.length) = a

def Prints (L : Layout) (m : World) (z b r i : m.D) (w : m.R.Word) :=
  L.Size m z b r i (m.h.size w) ∧
    ∀ x, m.R.LT x (offset m (m.h.size w)) → (Bit m.O w.raw x ↔ L.Read m z b r i x)

theorem Chunk.defn (m : World) (ts : List Tok) : Def2 m.O (Chunk m ts) := by
  intro Γ s x hs hx
  have hw : Num m.O Γ (fun _ => (m.R.word ts).raw) := Num.emb m.h Γ (Header.raw ts)
  unfold Chunk
  apply hw.sharpEx
  intro Δ t e j hj
  exact ((Num.radd m.h (hs.lift e) hj).eqS (hx.lift e)).and (Bit.definable (hw.lift e) hj)

theorem Piece.defn (L : Layout) (m : World) : Def4 m.O (L.Piece m) := by
  intro Γ i k a x hi hk ha hx
  have t := Num.rmul m.h ha (Num.emb m.h Γ 4)
  have e := Bit.definable hi hk
  exact ((hk.eqS hi.len).and (Chunk.defn m L.tail t hx)).or
    ((hi.len.leS hk).neg.and ((e.neg.and (Chunk.defn m (L.head false) t hx)).or
      (e.and (Chunk.defn m (L.head true) t hx))))

theorem span.num (L : Layout) (hx : Num m.O Γ X) (hy : Num m.O Γ Y) :
    Num m.O Γ (fun t => L.span m (X t) (Y t)) :=
  Num.radd m.h (Num.rmul m.h hx (Num.emb m.h Γ _)) (Num.rmul m.h hy (Num.emb m.h Γ _))

theorem Read.defn (L : Layout) (m : World) : Def5 m.O (L.Read m) := by
  intro Γ z b r i x hz hb hr hi hx
  unfold Read
  apply hi.sharpEx
  intro Δ t e k hk
  apply (hz.lift e).sharpEx
  intro Θ a f u hu
  have ef := e.comp f
  apply (Tally.defn false (hz.lift ef) (hb.lift ef) (hr.lift ef) (hi.lift ef) (hk.lift f) hu).and
  apply (hz.lift ef).sharpEx
  intro Λ q g v hv
  have h := ef.comp g
  have k' := hk.lift (f.comp g)
  exact (Tally.defn true (hz.lift h) (hb.lift h) (hr.lift h) (hi.lift h) k' hv).and
    (Piece.defn L m (hi.lift h) k' (span.num (m:=m) L (hu.lift g) hv) (hx.lift h))

variable {L : Layout} (g : Budget.Block m.h (m.O.len z) b r)

theorem span.add (L : Layout) (m : World) (u v p q : m.D) :
    L.span m (m.R.addFn u p) (m.R.addFn v q) =
      m.R.addFn (L.span m u v) (L.span m p q) := by
  unfold span
  rw [m.R.add_mul,m.R.add_mul,m.R.add_assoc,m.R.add_assoc,
    ← m.R.add_assoc (m.R.mulFn p _),m.R.add_comm (m.R.mulFn p _),m.R.add_assoc]

include g

theorem Place.total (L : Layout) (i : m.D) (hk : m.O.le k b) :
    ∃ a, L.Place m z b r i k a := by
  obtain ⟨u,hu⟩ := (tally_law m.h g false i).total _ hk
  obtain ⟨v,hv⟩ := (tally_law m.h g true i).total _ hk
  exact ⟨_,u,hu,v,hv,rfl⟩

theorem Place.unique (hk : m.O.le k b)
    (h : L.Place m z b r i k a) (f : L.Place m z b r i k s) : a=s := by
  obtain ⟨u,hu,v,hv,rfl⟩ := h
  obtain ⟨x,hx,y,hy,rfl⟩ := f
  rw [(tally_law m.h g false i).unique hk hu hx,(tally_law m.h g true i).unique hk hv hy]

theorem Place.zero (L : Layout) (i : m.D) :
    L.Place m z b r i m.O.zero (m.R.emb 0) := by
  refine ⟨_,(tally_law m.h g false i).zero,_,(tally_law m.h g true i).zero,?_⟩
  rw [span,← m.h.emb_zero,m.R.zero_mul,m.R.zero_mul,m.R.zero_add]

theorem Place.one (L : Layout) (hd : d = true ↔ Bit m.O i m.O.zero) :
    L.Place m z b r i m.O.one (m.R.emb (L.head d).length) := by
  have st (t) := tally_law m.h g t i
  have pos : ¬m.O.le b m.O.zero := by
    apply succ_not_le m.h
    rw [m.h.discrete.succ_zero]
    exact g.pos
  obtain ⟨a,ha⟩ := (st false).total _ g.pos
  obtain ⟨s,hs⟩ := (st true).total _ g.pos
  have u := (st false).step pos (st false).zero (d:=a) (by rwa [m.h.discrete.succ_zero])
  have v := (st true).step pos (st true).zero (d:=s) (by rwa [m.h.discrete.succ_zero])
  refine ⟨a,ha,s,hs,?_⟩
  cases d with
  | true =>
    have h := hd.mp rfl
    rw [(u.resolve_left (fun t => t.1 h)).2,(v.resolve_right (fun t => t.1 h)).2,
      span,m.h.discrete.succ_zero,← m.h.emb_one,← m.h.emb_zero,m.R.zero_mul,m.R.one_mul,m.R.zero_add]
  | false =>
    have h : ¬Bit m.O i m.O.zero := fun e => Bool.false_ne_true (hd.mpr e)
    rw [(u.resolve_right (fun t => t.1 h)).2,(v.resolve_left (fun t => h t.1)).2,
      span,m.h.discrete.succ_zero,← m.h.emb_one,← m.h.emb_zero,m.R.one_mul,m.R.zero_mul,m.R.add_zero]

theorem Place.shift (hk : m.O.le (m.O.succ k) b) (hd : d = true ↔ Bit m.O i m.O.zero)
    (h : L.Place m z b r (m.O.half i) k a) :
    L.Place m z b r i (m.O.succ k) (m.R.addFn (m.R.emb (L.head d).length) a) := by
  obtain ⟨u,hu,v,hv,e⟩ := Place.one g L hd
  obtain ⟨p,hp,q,hq,rfl⟩ := h
  refine ⟨_,Tally.shift m.h g hk hu hp,_,Tally.shift m.h g hk hv hq,?_⟩
  rw [← m.h.add_eq,← m.h.add_eq,span.add,e]

theorem Read.iff (hi : m.O.le (m.O.len i) b) :
    L.Read m z b r i x ↔ ∃ k, m.O.le k (m.O.len i) ∧
      ∃ a, L.Place m z b r i k a ∧ L.Piece m i k a x := by
  constructor
  · rintro ⟨k,hk,u,_,hu,v,_,hv,h⟩
    exact ⟨k,hk,_,⟨u,hu,v,hv,rfl⟩,h⟩
  · rintro ⟨k,hk,a,⟨u,hu,v,hv,rfl⟩,h⟩
    have bd (t) {c} (hc : Tally m.O t z b r i k c) :=
      m.h.discrete.trans ((tally_law m.h g t i).bound (m.h.discrete.trans hk hi) hc)
        (m.h.discrete.trans hk (m.h.discrete.trans hi g.fits))
    exact ⟨k,hk,u,bd false hu,hu,v,bd true hv,hv,h⟩

end Layout
end
end SIT.Sharp.Names

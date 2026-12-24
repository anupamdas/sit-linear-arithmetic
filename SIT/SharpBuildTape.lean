import SIT.SharpBuild

/-!
# Constructing and certifying the second tape

First the sharp digit prescription is followed by safe recursion. Once
that numerical tape is fixed, sharp induction on the sorted key positions
certifies a literal padded word for each slot. The slot proof requires a
local constructor with unique output only on valid earlier entries.
-/
namespace SIT.Sharp.Queue
open FragDef Semantics
variable {m : World} {Γ Δ : Ctx m.D} {σ : Val m.D} {x : Γ.X}
  {z sep n Z u c w i a p q k d : m.D} {K W : Test m.D} {L : Letters m.D}
  {F ok : Builder m}

theorem BuildDef.lift {F : Γ.X → Builder m} (h : BuildDef m Γ F)
    {s : Δ.X → Γ.X} (e : Ext Δ Γ s) : BuildDef m Δ (fun y => F (s y)) :=
  fun {_ _} v {_ _ _} => h (e.comp v)

theorem OkDef.lift {ok : Γ.X → Builder m} (h : OkDef m Γ ok)
    {s : Δ.X → Γ.X} (e : Ext Δ Γ s) : OkDef m Δ (fun y => ok (s y)) :=
  fun {_ _} v {_ _ _ _} => h (e.comp v)

def WriteWord (m : World) (F : Builder m) (i a w k d : m.D) :=
  ∃ v, F i a w v ∧ ((m.R.LT k (m.h.size v) ∧ Digit m v.raw k d) ∨
    (m.O.le (m.h.size v) k ∧ d = m.R.emb 16))

theorem BuildDef.write {F : Γ.X → Builder m} (hF : BuildDef m Γ F) :
    EntryDef m.O Γ (fun y => WriteWord m (F y)) := by
  intro Δ r g i a w k d hi ha hw hk hd
  apply hF g hi ha hw (G := fun y v => (m.R.LT (k y) (m.h.size v) ∧
    Digit m v.raw (k y) (d y)) ∨ (m.O.le (m.h.size v) (k y) ∧ d y = m.R.emb 16))
  intro Θ s l b hb
  have after := hb.size.leS (hk.lift l)
  exact (after.neg.and (hb.digit (hk.lift l) (hd.lift l))).or
    (after.and ((hd.lift l).eqS (Num.emb m.h Θ 16)))

theorem BuildPrior.write (h : BuildPrior m z sep n K L W Z u c F) :
    EntryPrior m.O z sep n K L W Z u c (WriteWord m F) :=
  fun i a p q slot w v same _ _ => exists_congr fun b =>
    and_congr (h i a p q slot w v same b) Iff.rfl

theorem BuildLiteral.write (h : BuildLiteral m z K L F) :
    EntryLiteral m.O z K L (WriteWord m F) :=
  fun i j a ia ja eq w _ _ => exists_congr fun b =>
    and_congr (h i j a ia ja eq w b) Iff.rfl

theorem WriteWord.spells {v : m.R.Word} {width : m.D}
    (fit : m.O.le (m.h.size v) width) (yes : F i a w v) (un : ∀ b, F i a w b → b = v) :
    Spells m width (WriteWord m F i a w) v := by
  refine ⟨fit,?_⟩
  intro k d _
  constructor
  · rintro ⟨b,y,h⟩
    cases un b y
    exact h
  · exact fun p => ⟨v,yes,p⟩

theorem Stored.defn {Z u n c w : Fn Γ} {ok : Γ.X → Builder m}
    (hZ : Num m.O Γ Z) (hu : Num m.O Γ u) (hn : Num m.O Γ n) (hc : Num m.O Γ c)
    (hw : Num m.O Γ w) (ho : OkDef m Γ ok) :
    QuadDef m.O Γ (fun y => Stored m (Z y) (u y) (n y) (c y) (ok y) (w y)) := by
  intro Δ r g i a p q hi ha hp _
  apply CellWord.bind (hZ.lift g) (hu.lift g) ((hc.mul hn.succ).lift g) (hw.lift g)
    ((hc.lift g).mul hp) ((hc.lift g).mul ha.succ)
    (F := fun y => ok (r y) (i y) (a y) (w (r y)))
  intro Θ s l b hb
  exact ho (g.comp l) (hi.lift l) (ha.lift l) (hw.lift (g.comp l)) hb

theorem Constructible.store (h : Constructible m z sep n K L W Z u c F ok)
    (tape : Described m.O z sep n K L W Z u c (WriteWord m F) w)
    (small : m.O.le (m.O.mul c (m.O.succ n)) (m.O.len Z))
    (pad : m.O.le (m.R.emb 16) (m.O.len Z))
    (fits : m.O.le (m.O.len (m.R.emb 16)) (m.O.len u))
    (slot : Slot m.O z sep n K L W i a p q)
    (earlier : Earlier m.O z sep n K L W (Stored m Z u n c ok w) p) :
    Stored m Z u n c ok w i a p q := by
  obtain ⟨v,yes,good,fit,un⟩ := h w i a p q slot earlier
  exact ⟨v,tape.entry small pad fits slot (WriteWord.spells fit yes un),good⟩

theorem buildTape {z sep n Z u c : Fn Γ} {K W : Γ.X → Test m.D} {L : Γ.X → Letters m.D}
    {F ok : Γ.X → Builder m} {v : m.D}
    (hx : Γ.sat σ x) (hz : Num m.O Γ z) (hs : Num m.O Γ sep) (hn : Num m.O Γ n)
    (hK : RuleDef m.O Γ K) (hL : TransDef m.O Γ L) (hW : RuleDef m.O Γ W)
    (hZ : Num m.O Γ Z) (hu : Num m.O Γ u) (hc : Num m.O Γ c)
    (hF : BuildDef m Γ F) (ho : OkDef m Γ ok)
    (idx : Indexed m.O (z x) (sep x) (n x) (K x) (L x) (W x))
    (small : m.O.le (m.O.mul (c x) (m.O.succ (n x))) (m.O.len (Z x)))
    (cap : m.O.le (m.O.mul (m.O.mul (c x) (m.O.succ (n x))) (m.O.len (u x))) (m.O.len v))
    (pad : m.O.le (m.R.emb 16) (m.O.len (Z x)))
    (fits : m.O.le (m.O.len (m.R.emb 16)) (m.O.len (u x)))
    (safe : BuildPrior m (z x) (sep x) (n x) (K x) (L x) (W x) (Z x) (u x) (c x) (F x))
    (lit : BuildLiteral m (z x) (K x) (L x) (F x))
    (step : Constructible m (z x) (sep x) (n x) (K x) (L x) (W x)
      (Z x) (u x) (c x) (F x) (ok x)) :
    ∃ w, m.O.le (m.O.len w) (m.O.mul (m.O.mul (c x) (m.O.succ (n x))) (m.O.len (u x))) ∧
      Complete m (z x) (sep x) (n x) (K x) (L x) (W x) (Z x) (u x) (c x) (ok x) w := by
  obtain ⟨w,bound,tape⟩ := describe m.h (F := fun y => WriteWord m (F y)) hx hz hs hn
    hK hL hW hZ hu hc hF.write idx small cap safe.write lit.write
  let V := fun y : Γ.push.X => Stored m (Z y.1) (u y.1) (n y.1) (c y.1) (ok y.1) y.2
  have defV : QuadDef m.O Γ.push V :=
    Stored.defn (ok := fun y : Γ.push.X => ok y.1) (hZ.lift Γ.ext) (hu.lift Γ.ext)
      (hn.lift Γ.ext) (hc.lift Γ.ext) (Num.last m.O Γ) (ho.lift Γ.ext)
  refine ⟨w,bound,?_⟩
  exact slotInduct m.h (Γ := Γ.push) (V := V) (K := fun y => K y.1)
    (L := fun y => L y.1) (W := fun y => W y.1) (Ctx.assign hx w)
    (hz.lift Γ.ext) (hs.lift Γ.ext) (hn.lift Γ.ext) (hK.lift Γ.ext)
    (hL.lift Γ.ext) (hW.lift Γ.ext) defV idx
    (fun _ _ _ _ slot earlier => step.store tape small pad fits slot earlier)

end SIT.Sharp.Queue

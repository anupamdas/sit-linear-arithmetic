import SIT.FragWordName
import SIT.FragCheckIntro

/-!
# Fixed inspection depth of axioms from word laws alone

Parallel to FragSchemaMap. All parameters here require HasWords only,
so these frame lemmas can be applied to T0 models.

`Frame` describes *only* a standard, finite part of a pair of words. Its
formula parameters can have nonstandard length. The same map on literal
formula words is used in all holes. Neither computability of this map nor
the existence of a description table is inferred here.
-/
namespace SIT.Sharp.Schema
open Semantics Words FragCheck.Pattern.Printed FragModal


variable {T : Theory} {m : Model T} (hp : T.HasWords)

inductive Frame (hp : T.HasWords) (f : m.R.Word → Prop) (F : m.R.Word → m.R.Word) :
    Nat → m.R.Word → m.R.Word → Prop
  | hole {n a} (ha : f a) : Frame hp f F n a (F a)
  | zero {n x} (hx : x.isName) : Frame hp f F n (zeroW hp m x) (zeroW hp m x)
  | eq {n x y} (hx : x.isName) (hy : y.isName) : Frame hp f F n (eqW hp m x y) (eqW hp m x y)
  | succ {n x y} (hx : x.isName) (hy : y.isName) : Frame hp f F n (succW hp m x y) (succW hp m x y)
  | le {n x y} (hx : x.isName) (hy : y.isName) : Frame hp f F n (leW hp m x y) (leW hp m x y)
  | add {n x y z} (hx : x.isName) (hy : y.isName) (hz : z.isName) :
      Frame hp f F n (addW hp m x y z) (addW hp m x y z)
  | mul {n x y z} (hx : x.isName) (hy : y.isName) (hz : z.isName) :
      Frame hp f F n (mulW hp m x y z) (mulW hp m x y z)
  | neg {n a a'} (ha : Frame hp f F n a a') : Frame hp f F (n+1) (negW hp m a) (negW hp m a')
  | imp {n a a' b b'} (ha : Frame hp f F n a a') (hb : Frame hp f F n b b') :
      Frame hp f F (n+1) (impW hp m a b) (impW hp m a' b')
  | iff {n a a' b b'} (ha : Frame hp f F n a a') (hb : Frame hp f F n b b') :
      Frame hp f F (n+1) (iffW hp m a b) (iffW hp m a' b')
  | all {n x a a'} (hx : x.isName) (ha : Frame hp f F n a a') :
      Frame hp f F (n+1) (allW hp m x a) (allW hp m x a')
  | bd {n x y a a'} (hx : x.isName) (hy : y.isName) (ha : Frame hp f F n a a') :
      Frame hp f F (n+1) (bdW hp m x y a) (bdW hp m x y a')

variable {f : m.R.Word → Prop} {F : m.R.Word → m.R.Word}

/-- The induction matrix is a hole, even at nonstandard length. -/
theorem Frame.induction {a : m.R.Word} (ha : f a) :
    Frame hp f F 8 (indW hp m a) (indW hp m (F a)) := by
  have x := FragWord.Word.var_name (m.laws hp) m.R 0
  have y := FragWord.Word.var_name (m.laws hp) m.R 1
  exact .imp (.neg (.imp
    (.all x (.imp (.zero x) (.hole ha)))
    (.neg (.all y (.imp
      (.all x (.imp (.eq x y) (.hole ha)))
      (.all x (.imp (.succ y x) (.hole ha))))))))
    (.all x (.hole ha))

/-- The variable test is literal and every permitted matrix is a formula.
The auxiliary check q can include the guarded rank test. -/
def syntaxTests (m : Model T) (f q : m.R.Word → Prop) : FragCheck.Pattern.Syntax m where
  form := f
  name := RingOps.Word.isName
  matrix a := f a ∧ q a

/-- The two positive requirements on a coherent replacement. -/
structure Preserves (f q : m.R.Word → Prop) (F : m.R.Word → m.R.Word) : Prop where
  form : ∀ {a}, f a → f (F a)
  matrix : ∀ {a}, (syntaxTests m f q).matrix a → (syntaxTests m f q).matrix (F a)

variable {q : m.R.Word → Prop}

set_option maxHeartbeats 3000000 in
/-- Only the occurrence of a fixed base axiom needs a depth bound other
than eight. Every other axiom transports along a finite frame, including
all name inequalities and the repeated copies of the induction matrix. -/
theorem Preserves.ax_frame (h : Preserves f q F) {w : m.R.Word}
    (hw : (syntaxTests m f q).ax hp w) :
    (∃ y, Frame hp f F 8 w y ∧ (syntaxTests m f q).ax hp y) ∨
      ∃ A ∈ T.axioms, m.R.word (word A) = w := by
  let g := syntaxTests m f q
  rcases hw with h'|h'|h'|h'|h'|h'
  · rcases h' with hw|hw|hw|hw|hw|hw
    · obtain ⟨A,_,hA,B,_,hB,rfl⟩ := hw
      refine Or.inl ⟨_,?_,g.ax_k hp (h.form hA) (h.form hB)⟩
      exact .imp (.hole hA) (.imp (.hole hB) (.hole hA))
    · obtain ⟨A,_,hA,B,_,hB,C,_,hC,rfl⟩ := hw
      refine Or.inl ⟨_,?_,g.ax_s hp (h.form hA) (h.form hB) (h.form hC)⟩
      exact .imp (.imp (.hole hA) (.imp (.hole hB) (.hole hC))) (.imp (.imp (.hole hA) (.hole hB)) (.imp (.hole hA) (.hole hC)))
    · obtain ⟨A,_,hA,B,_,hB,rfl⟩ := hw
      refine Or.inl ⟨_,?_,g.ax_cl hp (h.form hA) (h.form hB)⟩
      exact .imp (.imp (.neg (.hole hA)) (.neg (.hole hB))) (.imp (.hole hB) (.hole hA))
    · obtain ⟨A,_,hA,B,_,hB,rfl⟩ := hw
      refine Or.inl ⟨_,?_,g.ax_iL hp (h.form hA) (h.form hB)⟩
      exact .imp (.iff (.hole hA) (.hole hB)) (.imp (.hole hA) (.hole hB))
    · obtain ⟨A,_,hA,B,_,hB,rfl⟩ := hw
      refine Or.inl ⟨_,?_,g.ax_iR hp (h.form hA) (h.form hB)⟩
      exact .imp (.iff (.hole hA) (.hole hB)) (.imp (.hole hB) (.hole hA))
    · obtain ⟨A,_,hA,B,_,hB,rfl⟩ := hw
      refine Or.inl ⟨_,?_,g.ax_iI hp (h.form hA) (h.form hB)⟩
      exact .imp (.imp (.hole hA) (.hole hB)) (.imp (.imp (.hole hB) (.hole hA)) (.iff (.hole hA) (.hole hB)))
  · rcases h' with hw|hw|hw|hw|hw
    · obtain ⟨x,_,hx,A,_,hA,B,_,hB,rfl⟩ := hw
      refine Or.inl ⟨_,?_,g.ax_dist hp hx (h.form hA) (h.form hB)⟩
      exact .imp (.all hx (.imp (.hole hA) (.hole hB))) (.imp (.all hx (.hole hA)) (.all hx (.hole hB)))
    · obtain ⟨x,_,hx,A,_,hA,rfl⟩ := hw
      refine Or.inl ⟨_,?_,g.ax_t hp hx (h.form hA)⟩
      exact .imp (.all hx (.hole hA)) (.hole hA)
    · obtain ⟨x,_,hx,A,_,hA,rfl⟩ := hw
      refine Or.inl ⟨_,?_,g.ax_four hp hx (h.form hA)⟩
      exact .imp (.all hx (.hole hA)) (.all hx (.all hx (.hole hA)))
    · obtain ⟨x,_,hx,y,_,hy,A,_,hA,rfl⟩ := hw
      refine Or.inl ⟨_,?_,g.ax_comm hp hx hy (h.form hA)⟩
      exact .imp (.all hx (.all hy (.hole hA))) (.all hy (.all hx (.hole hA)))
    · obtain ⟨x,_,hx,A,_,hA,rfl⟩ := hw
      refine Or.inl ⟨_,?_,g.ax_five hp hx (h.form hA)⟩
      exact .imp (.neg (.all hx (.hole hA))) (.all hx (.neg (.all hx (.hole hA))))
  · rcases h' with hw|hw|hw|hw|hw|hw|hw
    · obtain ⟨x,_,hx,rfl⟩ := hw
      refine Or.inl ⟨_,?_,g.ax_eqRefl hp hx⟩
      exact .eq hx hx
    · obtain ⟨x,_,hx,y,_,hy,rfl⟩ := hw
      refine Or.inl ⟨_,?_,g.ax_eqSymm hp hx hy⟩
      exact .imp (.eq hx hy) (.eq hy hx)
    · obtain ⟨x,_,hx,y,_,hy,z,_,hz,rfl⟩ := hw
      refine Or.inl ⟨_,?_,g.ax_eqTrans hp hx hy hz⟩
      exact .imp (.eq hx hy) (.imp (.eq hy hz) (.eq hx hz))
    · obtain ⟨x,_,hx,y,_,hy,hxy,rfl⟩ := hw
      refine Or.inl ⟨_,?_,g.ax_den hp hx hy hxy⟩
      exact .neg (.all hx (.neg (.eq hx hy)))
    · obtain ⟨x,_,hx,y,_,hy,A,_,hA,rfl⟩ := hw
      refine Or.inl ⟨_,?_,g.ax_ax12 hp hx hy (h.form hA)⟩
      exact .imp (.eq hx hy) (.imp (.all hy (.hole hA)) (.all hx (.imp (.eq hx hy) (.hole hA))))
    · obtain ⟨x,_,hx,y,_,hy,A,_,hA,hxy,rfl⟩ := hw
      refine Or.inl ⟨_,?_,g.ax_bd hp hx hy (h.form hA) hxy⟩
      exact .iff (.bd hx hy (.hole hA)) (.all hx (.imp (.le hx hy) (.hole hA)))
    · obtain ⟨A,_,hA,rfl⟩ := hw
      refine Or.inl ⟨_,?_,g.ax_ind hp (h.matrix hA)⟩
      exact Frame.induction hp hA.1
  · rcases h' with hw|hw|hw|hw|hw|hw|hw|hw|hw|hw|hw
    · obtain ⟨x,_,hx,y,_,hy,rfl⟩ := hw
      refine Or.inl ⟨_,?_,g.ax_congr_zero hp hx hy⟩
      exact .imp (.eq hx hy) (.imp (.zero hx) (.zero hy))
    · obtain ⟨z,_,hz,x,_,hx,y,_,hy,rfl⟩ := hw
      refine Or.inl ⟨_,?_,g.ax_congr_succL hp hz hx hy⟩
      exact .imp (.eq hx hy) (.imp (.succ hx hz) (.succ hy hz))
    · obtain ⟨z,_,hz,x,_,hx,y,_,hy,rfl⟩ := hw
      refine Or.inl ⟨_,?_,g.ax_congr_succR hp hz hx hy⟩
      exact .imp (.eq hx hy) (.imp (.succ hz hx) (.succ hz hy))
    · obtain ⟨z,_,hz,x,_,hx,y,_,hy,rfl⟩ := hw
      refine Or.inl ⟨_,?_,g.ax_congr_leL hp hz hx hy⟩
      exact .imp (.eq hx hy) (.imp (.le hx hz) (.le hy hz))
    · obtain ⟨z,_,hz,x,_,hx,y,_,hy,rfl⟩ := hw
      refine Or.inl ⟨_,?_,g.ax_congr_leR hp hz hx hy⟩
      exact .imp (.eq hx hy) (.imp (.le hz hx) (.le hz hy))
    · obtain ⟨z,_,hz,t,_,ht,x,_,hx,y,_,hy,rfl⟩ := hw
      refine Or.inl ⟨_,?_,g.ax_congr_addL hp hz ht hx hy⟩
      exact .imp (.eq hx hy) (.imp (.add hx hz ht) (.add hy hz ht))
    · obtain ⟨z,_,hz,t,_,ht,x,_,hx,y,_,hy,rfl⟩ := hw
      refine Or.inl ⟨_,?_,g.ax_congr_addM hp hz ht hx hy⟩
      exact .imp (.eq hx hy) (.imp (.add hz hx ht) (.add hz hy ht))
    · obtain ⟨z,_,hz,t,_,ht,x,_,hx,y,_,hy,rfl⟩ := hw
      refine Or.inl ⟨_,?_,g.ax_congr_addR hp hz ht hx hy⟩
      exact .imp (.eq hx hy) (.imp (.add hz ht hx) (.add hz ht hy))
    · obtain ⟨z,_,hz,t,_,ht,x,_,hx,y,_,hy,rfl⟩ := hw
      refine Or.inl ⟨_,?_,g.ax_congr_mulL hp hz ht hx hy⟩
      exact .imp (.eq hx hy) (.imp (.mul hx hz ht) (.mul hy hz ht))
    · obtain ⟨z,_,hz,t,_,ht,x,_,hx,y,_,hy,rfl⟩ := hw
      refine Or.inl ⟨_,?_,g.ax_congr_mulM hp hz ht hx hy⟩
      exact .imp (.eq hx hy) (.imp (.mul hz hx ht) (.mul hz hy ht))
    · obtain ⟨z,_,hz,t,_,ht,x,_,hx,y,_,hy,rfl⟩ := hw
      refine Or.inl ⟨_,?_,g.ax_congr_mulR hp hz ht hx hy⟩
      exact .imp (.eq hx hy) (.imp (.mul hz ht hx) (.mul hz ht hy))
  · rcases h' with hw|hw|hw|hw|hw|hw
    · obtain ⟨y,_,hy,z,_,hz,x,_,hx,⟨hxy,hxz⟩,rfl⟩ := hw
      refine Or.inl ⟨_,?_,g.ax_vac_eq hp hy hz hx hxy hxz⟩
      exact .imp (.eq hy hz) (.all hx (.eq hy hz))
    · obtain ⟨y,_,hy,x,_,hx,hxy,rfl⟩ := hw
      refine Or.inl ⟨_,?_,g.ax_vac_zero hp hy hx hxy⟩
      exact .imp (.zero hy) (.all hx (.zero hy))
    · obtain ⟨y,_,hy,z,_,hz,x,_,hx,⟨hxy,hxz⟩,rfl⟩ := hw
      refine Or.inl ⟨_,?_,g.ax_vac_succ hp hy hz hx hxy hxz⟩
      exact .imp (.succ hy hz) (.all hx (.succ hy hz))
    · obtain ⟨y,_,hy,z,_,hz,t,_,ht,x,_,hx,⟨hxy,hxz,hxt⟩,rfl⟩ := hw
      refine Or.inl ⟨_,?_,g.ax_vac_add hp hy hz ht hx hxy hxz hxt⟩
      exact .imp (.add hy hz ht) (.all hx (.add hy hz ht))
    · obtain ⟨y,_,hy,z,_,hz,t,_,ht,x,_,hx,⟨hxy,hxz,hxt⟩,rfl⟩ := hw
      refine Or.inl ⟨_,?_,g.ax_vac_mul hp hy hz ht hx hxy hxz hxt⟩
      exact .imp (.mul hy hz ht) (.all hx (.mul hy hz ht))
    · obtain ⟨y,_,hy,z,_,hz,x,_,hx,⟨hxy,hxz⟩,rfl⟩ := hw
      refine Or.inl ⟨_,?_,g.ax_vac_le hp hy hz hx hxy hxz⟩
      exact .imp (.le hy hz) (.all hx (.le hy hz))
  · exact Or.inr h'

theorem Preserves.ax (h : Preserves f q F) {w : m.R.Word}
    (hw : (syntaxTests m f q).ax hp w)
    (hf : ∀ y, Frame hp f F 8 w y → F w = y)
    (hb : ∀ A ∈ T.axioms, m.R.word (word A) = w → F w = w) :
    (syntaxTests m f q).ax hp (F w) := by
  rcases h.ax_frame hp hw with ⟨y,hy,ha⟩ | ⟨A,ha,he⟩
  · rwa [hf y hy]
  · rwa [hb A ha he]

end SIT.Sharp.Schema

import SIT.SchemaIntro
import SIT.MatrixStandard

/-!
# Fixed inspection depth for actual internal axiom instances

`Frame` describes *only* a standard, finite part of a pair of words. Its
formula parameters can have nonstandard length. The same map on literal
formula words is used in all holes. Neither computability of this map nor
the existence of a description table is inferred here.
-/
namespace SIT.ModelSchema
open Semantics Words Printed MatrixScan
open Param (Model)

variable {m : Model}

inductive Frame (f : m.R.Word → Prop) (F : m.R.Word → m.R.Word) :
    Nat → m.R.Word → m.R.Word → Prop
  | hole {n a} (ha : f a) : Frame f F n a (F a)
  | zero {n x} (hx : x.isName) : Frame f F n (zeroW m x) (zeroW m x)
  | eq {n x y} (hx : x.isName) (hy : y.isName) : Frame f F n (eqW m x y) (eqW m x y)
  | succ {n x y} (hx : x.isName) (hy : y.isName) : Frame f F n (succW m x y) (succW m x y)
  | le {n x y} (hx : x.isName) (hy : y.isName) : Frame f F n (leW m x y) (leW m x y)
  | add {n x y z} (hx : x.isName) (hy : y.isName) (hz : z.isName) :
      Frame f F n (addW m x y z) (addW m x y z)
  | mul {n x y z} (hx : x.isName) (hy : y.isName) (hz : z.isName) :
      Frame f F n (mulW m x y z) (mulW m x y z)
  | neg {n a a'} (ha : Frame f F n a a') : Frame f F (n+1) (negW m a) (negW m a')
  | imp {n a a' b b'} (ha : Frame f F n a a') (hb : Frame f F n b b') :
      Frame f F (n+1) (impW m a b) (impW m a' b')
  | iff {n a a' b b'} (ha : Frame f F n a a') (hb : Frame f F n b b') :
      Frame f F (n+1) (iffW m a b) (iffW m a' b')
  | all {n x a a'} (hx : x.isName) (ha : Frame f F n a a') :
      Frame f F (n+1) (allW m x a) (allW m x a')
  | bd {n x y a a'} (hx : x.isName) (hy : y.isName) (ha : Frame f F n a a') :
      Frame f F (n+1) (bdW m x y a) (bdW m x y a')

variable {f : m.R.Word → Prop} {F : m.R.Word → m.R.Word}

/-- The induction matrix is a hole, even at nonstandard length. -/
theorem Frame.induction {a : m.R.Word} (ha : f a) :
    Frame f F 8 (indW m a) (indW m (F a)) := by
  have x := RingOps.Word.var_name m.ind m.R 0
  have y := RingOps.Word.var_name m.ind m.R 1
  exact .imp (.neg (.imp
    (.all x (.imp (.zero x) (.hole ha)))
    (.neg (.all y (.imp
      (.all x (.imp (.eq x y) (.hole ha)))
      (.all x (.imp (.succ y x) (.hole ha))))))))
    (.all x (.hole ha))

/-- The two positive requirements on a coherent replacement. -/
structure Preserves (f : m.R.Word → Prop) (F : m.R.Word → m.R.Word) : Prop where
  form : ∀ {a}, f a → f (F a)
  matrix : ∀ {a}, (syntaxTests m f).matrix a → (syntaxTests m f).matrix (F a)

set_option maxHeartbeats 3000000 in
/-- Only the occurrence of a fixed base axiom needs a depth bound other
than eight. Every other axiom transports along a finite frame, including
all name inequalities and the repeated copies of the induction matrix. -/
theorem Preserves.ax_frame (h : Preserves f F) {w : m.R.Word}
    (hw : (syntaxTests m f).ax w) :
    (∃ y, Frame f F 8 w y ∧ (syntaxTests m f).ax y) ∨
      ∃ A ∈ Arithmetic.base, m.R.word (word A) = w := by
  let g := syntaxTests m f
  rcases hw with h'|h'|h'|h'|h'|h'
  · rcases h' with hw|hw|hw|hw|hw|hw
    · obtain ⟨A,_,hA,B,_,hB,rfl⟩ := hw
      refine Or.inl ⟨_,?_,g.ax_k (h.form hA) (h.form hB)⟩
      exact .imp (.hole hA) (.imp (.hole hB) (.hole hA))
    · obtain ⟨A,_,hA,B,_,hB,C,_,hC,rfl⟩ := hw
      refine Or.inl ⟨_,?_,g.ax_s (h.form hA) (h.form hB) (h.form hC)⟩
      exact .imp (.imp (.hole hA) (.imp (.hole hB) (.hole hC))) (.imp (.imp (.hole hA) (.hole hB)) (.imp (.hole hA) (.hole hC)))
    · obtain ⟨A,_,hA,B,_,hB,rfl⟩ := hw
      refine Or.inl ⟨_,?_,g.ax_cl (h.form hA) (h.form hB)⟩
      exact .imp (.imp (.neg (.hole hA)) (.neg (.hole hB))) (.imp (.hole hB) (.hole hA))
    · obtain ⟨A,_,hA,B,_,hB,rfl⟩ := hw
      refine Or.inl ⟨_,?_,g.ax_iL (h.form hA) (h.form hB)⟩
      exact .imp (.iff (.hole hA) (.hole hB)) (.imp (.hole hA) (.hole hB))
    · obtain ⟨A,_,hA,B,_,hB,rfl⟩ := hw
      refine Or.inl ⟨_,?_,g.ax_iR (h.form hA) (h.form hB)⟩
      exact .imp (.iff (.hole hA) (.hole hB)) (.imp (.hole hB) (.hole hA))
    · obtain ⟨A,_,hA,B,_,hB,rfl⟩ := hw
      refine Or.inl ⟨_,?_,g.ax_iI (h.form hA) (h.form hB)⟩
      exact .imp (.imp (.hole hA) (.hole hB)) (.imp (.imp (.hole hB) (.hole hA)) (.iff (.hole hA) (.hole hB)))
  · rcases h' with hw|hw|hw|hw|hw
    · obtain ⟨x,_,hx,A,_,hA,B,_,hB,rfl⟩ := hw
      refine Or.inl ⟨_,?_,g.ax_dist hx (h.form hA) (h.form hB)⟩
      exact .imp (.all hx (.imp (.hole hA) (.hole hB))) (.imp (.all hx (.hole hA)) (.all hx (.hole hB)))
    · obtain ⟨x,_,hx,A,_,hA,rfl⟩ := hw
      refine Or.inl ⟨_,?_,g.ax_t hx (h.form hA)⟩
      exact .imp (.all hx (.hole hA)) (.hole hA)
    · obtain ⟨x,_,hx,A,_,hA,rfl⟩ := hw
      refine Or.inl ⟨_,?_,g.ax_four hx (h.form hA)⟩
      exact .imp (.all hx (.hole hA)) (.all hx (.all hx (.hole hA)))
    · obtain ⟨x,_,hx,y,_,hy,A,_,hA,rfl⟩ := hw
      refine Or.inl ⟨_,?_,g.ax_comm hx hy (h.form hA)⟩
      exact .imp (.all hx (.all hy (.hole hA))) (.all hy (.all hx (.hole hA)))
    · obtain ⟨x,_,hx,A,_,hA,rfl⟩ := hw
      refine Or.inl ⟨_,?_,g.ax_five hx (h.form hA)⟩
      exact .imp (.neg (.all hx (.hole hA))) (.all hx (.neg (.all hx (.hole hA))))
  · rcases h' with hw|hw|hw|hw|hw|hw|hw
    · obtain ⟨x,_,hx,rfl⟩ := hw
      refine Or.inl ⟨_,?_,g.ax_eqRefl hx⟩
      exact .eq hx hx
    · obtain ⟨x,_,hx,y,_,hy,rfl⟩ := hw
      refine Or.inl ⟨_,?_,g.ax_eqSymm hx hy⟩
      exact .imp (.eq hx hy) (.eq hy hx)
    · obtain ⟨x,_,hx,y,_,hy,z,_,hz,rfl⟩ := hw
      refine Or.inl ⟨_,?_,g.ax_eqTrans hx hy hz⟩
      exact .imp (.eq hx hy) (.imp (.eq hy hz) (.eq hx hz))
    · obtain ⟨x,_,hx,y,_,hy,hxy,rfl⟩ := hw
      refine Or.inl ⟨_,?_,g.ax_den hx hy hxy⟩
      exact .neg (.all hx (.neg (.eq hx hy)))
    · obtain ⟨x,_,hx,y,_,hy,A,_,hA,rfl⟩ := hw
      refine Or.inl ⟨_,?_,g.ax_ax12 hx hy (h.form hA)⟩
      exact .imp (.eq hx hy) (.imp (.all hy (.hole hA)) (.all hx (.imp (.eq hx hy) (.hole hA))))
    · obtain ⟨x,_,hx,y,_,hy,A,_,hA,hxy,rfl⟩ := hw
      refine Or.inl ⟨_,?_,g.ax_bd hx hy (h.form hA) hxy⟩
      exact .iff (.bd hx hy (.hole hA)) (.all hx (.imp (.le hx hy) (.hole hA)))
    · obtain ⟨A,_,hA,rfl⟩ := hw
      refine Or.inl ⟨_,?_,g.ax_ind (h.matrix hA)⟩
      exact Frame.induction hA.1
  · rcases h' with hw|hw|hw|hw|hw|hw|hw|hw|hw|hw|hw
    · obtain ⟨x,_,hx,y,_,hy,rfl⟩ := hw
      refine Or.inl ⟨_,?_,g.ax_congr_zero hx hy⟩
      exact .imp (.eq hx hy) (.imp (.zero hx) (.zero hy))
    · obtain ⟨z,_,hz,x,_,hx,y,_,hy,rfl⟩ := hw
      refine Or.inl ⟨_,?_,g.ax_congr_succL hz hx hy⟩
      exact .imp (.eq hx hy) (.imp (.succ hx hz) (.succ hy hz))
    · obtain ⟨z,_,hz,x,_,hx,y,_,hy,rfl⟩ := hw
      refine Or.inl ⟨_,?_,g.ax_congr_succR hz hx hy⟩
      exact .imp (.eq hx hy) (.imp (.succ hz hx) (.succ hz hy))
    · obtain ⟨z,_,hz,x,_,hx,y,_,hy,rfl⟩ := hw
      refine Or.inl ⟨_,?_,g.ax_congr_leL hz hx hy⟩
      exact .imp (.eq hx hy) (.imp (.le hx hz) (.le hy hz))
    · obtain ⟨z,_,hz,x,_,hx,y,_,hy,rfl⟩ := hw
      refine Or.inl ⟨_,?_,g.ax_congr_leR hz hx hy⟩
      exact .imp (.eq hx hy) (.imp (.le hz hx) (.le hz hy))
    · obtain ⟨z,_,hz,t,_,ht,x,_,hx,y,_,hy,rfl⟩ := hw
      refine Or.inl ⟨_,?_,g.ax_congr_addL hz ht hx hy⟩
      exact .imp (.eq hx hy) (.imp (.add hx hz ht) (.add hy hz ht))
    · obtain ⟨z,_,hz,t,_,ht,x,_,hx,y,_,hy,rfl⟩ := hw
      refine Or.inl ⟨_,?_,g.ax_congr_addM hz ht hx hy⟩
      exact .imp (.eq hx hy) (.imp (.add hz hx ht) (.add hz hy ht))
    · obtain ⟨z,_,hz,t,_,ht,x,_,hx,y,_,hy,rfl⟩ := hw
      refine Or.inl ⟨_,?_,g.ax_congr_addR hz ht hx hy⟩
      exact .imp (.eq hx hy) (.imp (.add hz ht hx) (.add hz ht hy))
    · obtain ⟨z,_,hz,t,_,ht,x,_,hx,y,_,hy,rfl⟩ := hw
      refine Or.inl ⟨_,?_,g.ax_congr_mulL hz ht hx hy⟩
      exact .imp (.eq hx hy) (.imp (.mul hx hz ht) (.mul hy hz ht))
    · obtain ⟨z,_,hz,t,_,ht,x,_,hx,y,_,hy,rfl⟩ := hw
      refine Or.inl ⟨_,?_,g.ax_congr_mulM hz ht hx hy⟩
      exact .imp (.eq hx hy) (.imp (.mul hz hx ht) (.mul hz hy ht))
    · obtain ⟨z,_,hz,t,_,ht,x,_,hx,y,_,hy,rfl⟩ := hw
      refine Or.inl ⟨_,?_,g.ax_congr_mulR hz ht hx hy⟩
      exact .imp (.eq hx hy) (.imp (.mul hz ht hx) (.mul hz ht hy))
  · rcases h' with hw|hw|hw|hw|hw|hw
    · obtain ⟨y,_,hy,z,_,hz,x,_,hx,⟨hxy,hxz⟩,rfl⟩ := hw
      refine Or.inl ⟨_,?_,g.ax_vac_eq hy hz hx hxy hxz⟩
      exact .imp (.eq hy hz) (.all hx (.eq hy hz))
    · obtain ⟨y,_,hy,x,_,hx,hxy,rfl⟩ := hw
      refine Or.inl ⟨_,?_,g.ax_vac_zero hy hx hxy⟩
      exact .imp (.zero hy) (.all hx (.zero hy))
    · obtain ⟨y,_,hy,z,_,hz,x,_,hx,⟨hxy,hxz⟩,rfl⟩ := hw
      refine Or.inl ⟨_,?_,g.ax_vac_succ hy hz hx hxy hxz⟩
      exact .imp (.succ hy hz) (.all hx (.succ hy hz))
    · obtain ⟨y,_,hy,z,_,hz,t,_,ht,x,_,hx,⟨hxy,hxz,hxt⟩,rfl⟩ := hw
      refine Or.inl ⟨_,?_,g.ax_vac_add hy hz ht hx hxy hxz hxt⟩
      exact .imp (.add hy hz ht) (.all hx (.add hy hz ht))
    · obtain ⟨y,_,hy,z,_,hz,t,_,ht,x,_,hx,⟨hxy,hxz,hxt⟩,rfl⟩ := hw
      refine Or.inl ⟨_,?_,g.ax_vac_mul hy hz ht hx hxy hxz hxt⟩
      exact .imp (.mul hy hz ht) (.all hx (.mul hy hz ht))
    · obtain ⟨y,_,hy,z,_,hz,x,_,hx,⟨hxy,hxz⟩,rfl⟩ := hw
      refine Or.inl ⟨_,?_,g.ax_vac_le hy hz hx hxy hxz⟩
      exact .imp (.le hy hz) (.all hx (.le hy hz))
  · exact Or.inr h'

theorem Preserves.ax (h : Preserves f F) {w : m.R.Word}
    (hw : (syntaxTests m f).ax w)
    (hf : ∀ y, Frame f F 8 w y → F w = y)
    (hb : ∀ A ∈ Arithmetic.base, m.R.word (word A) = w → F w = w) :
    (syntaxTests m f).ax (F w) := by
  rcases h.ax_frame hw with ⟨y,hy,ha⟩ | ⟨A,ha,he⟩
  · rwa [hf y hy]
  · rwa [hb A ha he]

end SIT.ModelSchema

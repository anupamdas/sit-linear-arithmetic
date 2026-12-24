import Rank.TrimSolve

/-!
# Constructor laws at every marked word, including short ones
-/
namespace Rank.Warp.Trim

open SIT SIT.FragBuss SIT.FragDef SIT.Semantics SIT.Words Rank.Engine Rank.Print
open scoped SIT.Sharp
noncomputable section
variable {m : Engine} [Engine.Wide m] {x y z a b c p w : T m} {t n : m.X}
  {xs ys : List (T m)} {f : T m → T m}

open Sharp.Mark Sharp.Grammar
open FragLengthGraph (lengthF)

namespace Solved

variable (r : Solved t p f)
include r

theorem small (b : size x ≤ t) : f x = x := by
  rw [r x,stage,if_neg (fun h => h.2 b),baseWord,if_pos b]

theorem unmarked (h : ¬Marked p x) (b : t < size x) : f x = fallback (W0 m) := by
  rw [r x,stage,if_neg (fun g => h g.1),baseWord,if_neg (not_le_of_gt b)]

theorem at_frame (q : Frame m) (g : q.Valid) (h : Marked p q.print) :
    f q.print = expand f q := by
  rcases le_or_gt (size q.print) t with b|b
  · have u (z : T m) (s : SortOf) (e : size z < size q.print) :
        part f s z = z := by
      cases s
      · rfl
      · exact r.small (e.le.trans b)
      · rfl
    rw [r.small b,expand,u _ _ q.parts.1,u _ _ q.parts.2.1,u _ _ q.parts.2.2]
    rfl
  rw [r q.print,stage,if_pos ⟨h,b⟩,on_frame _ q g]

theorem atom (h : Marked p x) (a : Atomic x) : f x = x := by
  cases a with
  | @zero x hx =>
    have e := r.at_frame ⟨.zero,x,nil m,nil m⟩ ⟨by dsimp only; decide,hx,rfl,rfl⟩
      (by rw [Frame.pr1]; exact h)
    change f (Frame.mk .zero x (nil m) (nil m)).print = (Frame.mk .zero x (nil m) (nil m)).print at e
    rwa [Frame.pr1] at e
  | @two d x y q hx hy =>
    simp only [List.mem_cons,List.not_mem_nil,or_false] at q
    rcases q with rfl|rfl|rfl
    · have e := r.at_frame ⟨.eq,x,y,nil m⟩ ⟨by dsimp only; decide,hx,hy,rfl⟩ (by rw [Frame.pr2]; exact h)
      change f (Frame.mk .eq x y (nil m)).print = (Frame.mk .eq x y (nil m)).print at e
      rwa [Frame.pr2] at e
    · have e := r.at_frame ⟨.succ,x,y,nil m⟩ ⟨by dsimp only; decide,hx,hy,rfl⟩ (by rw [Frame.pr2]; exact h)
      change f (Frame.mk .succ x y (nil m)).print = (Frame.mk .succ x y (nil m)).print at e
      rwa [Frame.pr2] at e
    · have e := r.at_frame ⟨.le,x,y,nil m⟩ ⟨by dsimp only; decide,hx,hy,rfl⟩ (by rw [Frame.pr2]; exact h)
      change f (Frame.mk .le x y (nil m)).print = (Frame.mk .le x y (nil m)).print at e
      rwa [Frame.pr2] at e
  | @three d x y z q hx hy hz =>
    simp only [List.mem_cons,List.not_mem_nil,or_false] at q
    rcases q with rfl|rfl
    · exact r.at_frame ⟨.add,x,y,z⟩ ⟨by dsimp only; decide,hx,hy,hz⟩ h
    · exact r.at_frame ⟨.mul,x,y,z⟩ ⟨by dsimp only; decide,hx,hy,hz⟩ h

theorem neg (h : Marked p (ng x)) (a : Formed x) : f (ng x) = ng (f x) := by
  have e := r.at_frame ⟨.neg,x,nil m,nil m⟩ ⟨by dsimp only; decide,a,rfl,rfl⟩
    (by rw [Frame.pr1]; exact h)
  change f (Frame.mk .neg x (nil m) (nil m)).print = (Frame.mk .neg (f x) (nil m) (nil m)).print at e
  simpa only [Frame.pr1] using e

theorem imp (h : Marked p (im x y)) (a : Formed x) (b : Formed y) :
    f (im x y) = im (f x) (f y) := by
  have e := r.at_frame ⟨.imp,x,y,nil m⟩ ⟨by dsimp only; decide,a,b,rfl⟩
    (by rw [Frame.pr2]; exact h)
  change f (Frame.mk .imp x y (nil m)).print = (Frame.mk .imp (f x) (f y) (nil m)).print at e
  simpa only [Frame.pr2] using e

theorem iff (h : Marked p (bi x y)) (a : Formed x) (b : Formed y) :
    f (bi x y) = bi (f x) (f y) := by
  have e := r.at_frame ⟨.iff,x,y,nil m⟩ ⟨by dsimp only; decide,a,b,rfl⟩
    (by rw [Frame.pr2]; exact h)
  change f (Frame.mk .iff x y (nil m)).print = (Frame.mk .iff (f x) (f y) (nil m)).print at e
  simpa only [Frame.pr2] using e

theorem all (h : Marked p (al x y)) (a : x.isName) (b : Formed y) :
    f (al x y) = al x (f y) := by
  have e := r.at_frame ⟨.all,x,y,nil m⟩ ⟨by dsimp only; decide,a,b,rfl⟩
    (by rw [Frame.pr2]; exact h)
  change f (Frame.mk .all x y (nil m)).print = (Frame.mk .all x (f y) (nil m)).print at e
  simpa only [Frame.pr2] using e

theorem bounded (h : Marked p (bd x y z)) (a : x.isName) (b : y.isName) (c : Formed z) :
    f (bd x y z) = bd x y (f z) :=
  r.at_frame ⟨.bd,x,y,z⟩ ⟨by dsimp only; decide,a,b,c⟩ h

end Solved

end
end Rank.Warp.Trim

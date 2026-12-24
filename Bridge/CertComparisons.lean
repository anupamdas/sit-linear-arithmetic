import Bridge.CertJobs

/-! # Retrieving literal separation premises from the name answers -/
namespace SIT.Sharp.Recast.CertTape.Local
variable [View]
open Words
open Recast.Names (Request Answered Answers Index wrappedWord)
open Node.Plain (J)
noncomputable section
variable {m : World} {p B q x y : m.R.Word} {d : Nat} {W : List Nat}
    {u : Build.Data p d W} {t : Tok} {j : J} {a f : Triple m}

theorem separations (hy : u.name x y)
    (answers : ∀ i ∈ [1,2,3,4], m.O.le (m.h.size (m.R.word (varWord i))) (m.h.size x) →
        Answered u (x,m.R.word (varWord i)) q) :
    ∀ i ∈ [1,2,3,4], x ≠ m.R.word (varWord i) →
      m.O.le (m.h.size (m.R.word (varWord i))) (m.h.size x) →
      m.stream.member q (Names.separated y (m.R.word (word (Node.ref W i)))) := by
  intro i hi ne le
  have orig := hy
  obtain ⟨v,idx,lv,_⟩ := orig
  have target := Sharp.Names.Index.standard m i
  have le' := le
  rw [target.size,idx.size] at le'
  have small := m.R.trans (m.h.len_mono ((m.h.discrete.add_le _ _ m.O.one).mpr le')) lv
  obtain ⟨b,hb⟩ := Names.Layout.Prints.total u.names (Names.layout W) small
  have named : u.name (m.R.word (varWord i)) b := ⟨_,target,small,hb⟩
  have e := (answers i hi le).apart hy named ne
  rw [Names.Graph.standard u.names i named] at e
  exact e

theorem Args.answer (h : Args u B t a f) (k : kind t j = false)
    (g : Answers u jobList (task u) B q) {i : Nat} (hi : i ∈ [0,1,2,3,4])
    (le : m.O.le (m.h.size (m.R.word (varWord i))) (m.h.size (a j))) :
    Answered u (a j,m.R.word (varWord i)) q :=
  g _ (job_mem j hi) _ (.inl ⟨a j,⟨t,a,f,h,k,rfl,le⟩,rfl⟩)

theorem Args.answerZero (h : Args u B t a f) (k : kind t j = false)
    (g : Answers u jobList (task u) B q) :
    Answered u (a j,m.R.word (varWord 0)) q := by
  have h' := h.2.2.2 j
  rw [k] at h'
  obtain ⟨i,e⟩ := Sharp.Names.Index.exists_index (m := m) h'.1
  apply h.answer k g (by simp)
  rw [(Sharp.Names.Index.standard m 0).size,e.size,m.h.emb_zero]
  exact add_r m.h (m.h.discrete.least _) _

end
end SIT.Sharp.Recast.CertTape.Local

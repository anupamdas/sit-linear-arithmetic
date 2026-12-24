import Bridge.LocalPrint
import Bridge.Batch

/-!
# Verifying a complete row of the certificate tape

The left part of the row prints the finite list of unary name comparisons.
The right part projects the comparisons used by this constructor, then
proves its formation and matrix facts. Shrinking the padding preserves
both endpoints of the row, including when the key is discarded.
-/
namespace SIT.Sharp.Recast.Replay
variable [View]
open FragDef Semantics FragLengthGraph Slots CertTape
noncomputable section
variable {m : World} {p : m.R.Word} {W : List Nat} {d i k : Nat}
  {u : Build.Data p d W} {c : Axiom.Collection W} {Γ : Ctx m.D}
  {S : Build.Map m} {T : CertTape.Rows m} {g : Names.Programs W}

structure Covers (g : Names.Programs W) (u : Build.Data p d W) (c : Axiom.Collection W)
    (S : Build.Map m) (k : Nat) (T : CertTape.Rows m) : Prop where
  empty : ∀ {i s t B}, slots p d i B → Build.At p d u.z u.t i (m.h.size B) s t →
    ¬Mark.retained lengthF p d B →
    T s t (m.O.mul (m.R.emb k) s) (m.O.mul (m.R.emb k) (m.O.succ t)) m.stream.empty
  batch : ∀ {i s t B}, slots p d i B → Build.At p d u.z u.t i (m.h.size B) s t →
    Mark.retained lengthF p d B → ∀ {a b w}, Names.batch g u (queries c) (ask u B)
      (m.O.mul (m.R.emb k) s) (m.h.size B) a b w → T s t a b w
  final : ∀ {i s t B}, slots p d i B → Build.At p d u.z u.t i (m.h.size B) s t →
    Mark.retained lengthF p d B → ∀ {w}, S B w →
    T s t (Names.stop g m (queries c).length (m.O.mul (m.R.emb k) s) (m.h.size B))
      (m.O.mul (m.R.emb k) (m.O.succ t)) w

theorem step (r : Print u i S) (del : Delivers u c S) (h : Covers g u c S k T) :
    CertTape.Step u k T (More u (AnswersAt u c)) := by
  intro i s t B key atSlot n keep tok C out comp copy Γ σ x hx hr hout hc q pref st good early
  by_cases hb : Mark.retained lengthF p d B
  · have le := m.R.trans (Slots.size_le_of_occurs (Mark.retained_inside hb)) (size_bound p)
    obtain ⟨v,pv,cv,ext,gv,ans⟩ := Names.batch_run (u:=u) (B:=B) (H:=ask u B) g hx hr hout hc
      (queries c) le (fun j hj => asked u B j hj) comp
      (fun {_ _ _} y => copy (h.batch key atSlot hb y)) pref st good
    obtain ⟨w,sw⟩ := r.existsWord hb
    obtain ⟨pvw,cvw⟩ := (copy (h.final key atSlot hb sw)).advance comp pv cv
    have a : AnswersAt u c B v := ans
    obtain ⟨gvw,fw⟩ := del sw hb gv (fun A ha lt => stable u ext (early A ha lt).1) a
    exact ⟨_,pvw,gvw,cvw,fun _ => ⟨fw,Names.Answers.stable ((Pref.refl v).extend w) a⟩⟩
  · exact ⟨q,pref,good,(copy (h.empty key atSlot hb)).gap comp st,fun f => (hb f).elim⟩

theorem certify {σ : Val m.D} {x : Γ.X} (hx : Γ.sat σ x) (hr : u.Readers Γ)
    (reader : CertTape.Reader u Γ T) (room : CertTape.Room u k T)
    (r : Print u i S) (del : Delivers u c S) (h : Covers g u c S k T) :
    ∃ q, ValidPrefix q ∧ Done u c q ∧
      m.O.le (m.h.size q) (m.O.mul (m.R.emb (CertTape.cost d k)) (m.O.len p.code)) :=
  CertTape.withNames u hx hr (Names.Answers.defn hr
    (fun j _ {_ _} e {_} hv => read (hr.lift e) hv j))
    Names.Answers.stable reader room (step r del h)

end
end SIT.Sharp.Recast.Replay

import Formalizations.CHBracket.TailAssembly
import Formalizations.CHBracket.Reading

/-!
# Extending one step in a Boolean thread

The projection of a later event covers the current prefix. Refine
each protected face to find a continuation in that event, then
assemble them. The continuation preserves all protected splits.
-/

namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical
open Set Filter Topology Forcing
open scoped Classical
noncomputable section
variable {Λ : Type} [LinearOrder Λ]
open Cardinal

variable {D : Λ → Type} [∀ i, Inhabited (D i)] {s t u : WithTop Λ}

namespace Plan

variable {n : ℕ} {S : Finset Λ} {p q r : Full D}

def available (s : WithTop Λ) (b : Completion (Plan D t)) (p : Full D) : Prop :=
  ∃ r : Plan D t, r.cut s = p.cut s ∧ cone r ≤ b

theorem available_down (l : s ≤ t) {b : Completion (Plan D t)} (h : available s b p)
    (le : q ≤ p) : available s b q := by
  obtain ⟨r,e,m⟩ := h
  have k : q.cut s ≤ r.cut s := (cut_mono le s).trans_eq e.symm
  exact ⟨splice k l,cut_splice k l,(cone_mono (splice_le k l)).trans m⟩

theorem available_dense (l : s ≤ t) {b : Completion (Plan D t)}
    (h : cone (p.cut s) ≤ project ((system D).incl l) b) :
    ∃ q ≤ p, available s b q := by
  have nz : ((system D).incl l) (cone (p.cut s)) ⊓ b ≠ ⊥ :=
    mt (project_inf_eq_bot _).mpr (fun e => cone_pos _ ((inf_eq_left.mpr h).symm.trans e))
  obtain ⟨_,⟨r,rfl⟩,k⟩ := cone_dense.2 _ nz
  have u : cone (r.cut s) ≤ cone (p.cut s) :=
    ((system D).below_iff l).mp (k.trans inf_le_left)
  obtain ⟨v,vr,vp⟩ := cone_compat.mp (by rw [inf_eq_left.mpr u]; exact cone_pos _)
  exact ⟨splice vp le_top,splice_le vp le_top,splice vr l,
    (cut_splice vr l).trans (cut_splice vp le_top).symm,
    (cone_mono (splice_le vr l)).trans (k.trans inf_le_right)⟩

theorem extend_thread [OrderBot Λ] [WellFoundedLT Λ] (l : s ≤ t) {b : Completion (Plan D t)}
    (h : cone (p.cut s) ≤ project ((system D).incl l) b)
    (a : BeforeCut s p) (used : ↑S ⊆ p.supp) (n : ℕ) :
    ∃ q : Full D, Pure (S,n) p q ∧ BeforeCut t q ∧ cone (q.cut t) ≤ b := by
  obtain ⟨r,pr,ok⟩ := (fronts D).decide (S,n) p (available s b)
    (fun _ _ le e => available_down l e le)
    (fun _ le => available_dense l ((cone_mono (cut_mono le _)).trans h))
  have pure : Pure (S,n) p r := pr
  have each (d : Assignment S n) : ∃ w : Plan D t, w.cut s = (face S d r).cut s ∧
      cone w ≤ b := ok d
  choose w e m using each
  let T : Table r s t S n := ⟨fun i hi => a _ (used hi),
    used.trans (Extends.supp pure.sub),w,e⟩
  have same : (T.join.cut ⊤).cut s = r.cut s := (cut_cut _ le_top).trans T.same
  refine ⟨T.join.cut ⊤,pure.under_cut a T.bound same,before_top _,?_⟩
  apply ((system D).below_iff (show t ≤ ⊤ from le_top)).mp
  refine (face_cover _ S n).trans (iSup_le fun d => ?_)
  apply ((system D).below_iff (show t ≤ ⊤ from le_top)).mpr
  exact (cone_mono (le_resume.mp (T.realize d))).trans (m d)

end Plan

end
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical

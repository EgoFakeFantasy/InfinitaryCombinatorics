import Formalizations.UniversalNull.ChainProbability

/-! A thread with a prescribed first value through a well-ordered
system. The predecessor-free case needs extension of the whole coherent
history. Pairwise surjectivity alone is not used at limits. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
open MeasureTheory Filter Set SamplerState InfinitaryCombinatorics.Forcing
open scoped ENNReal Topology
universe u

open Relative
open scoped InfinitaryCombinatorics.Forcing
variable {κ : Type u} [LinearOrder κ]

theorem choose_thread [WellFoundedLT κ] {W : κ → Type*}
    (R : ∀ {i j}, i < j → W i → W j → Prop) (s : κ) (p : W s)
    (inh : ∀ i, s ≤ i → Nonempty (W i))
    (advance : ∀ i, s < i → ∀ x : ∀ j, j < i → s ≤ j → W j,
      (∀ j (hj : j < i) (sj : s ≤ j) k (jk : j < k) (hk : k < i),
        R jk (x j hj sj) (x k hk (sj.trans jk.le))) →
      ∃ y : W i, ∀ j (hj : j < i) (sj : s ≤ j), R hj (x j hj sj) y) :
    ∃ t : ∀ i, s ≤ i → W i, t s le_rfl = p ∧
      ∀ i (si : s ≤ i) j (ij : i < j), R ij (t i si) (t j (si.trans ij.le)) := by
  classical
  let C (i) := s ≤ i → W i
  let go (i : κ) (x : ∀ j, j < i → C j) : C i := fun h =>
    if e : s = i then e ▸ p
    else if a : ∀ j (hj : j < i) (sj : s ≤ j) k (jk : j < k) (hk : k < i),
        R jk (x j hj sj) (x k hk (sj.trans jk.le)) then
      (advance i (lt_of_le_of_ne h e) x a).choose
    else Classical.choice (inh i h)
  let wf : WellFounded ((· < ·) : κ → κ → Prop) := wellFounded_lt
  let t : ∀ i, C i := wf.fix go
  have eq (i) : t i = go i (fun j _ => t j) := WellFounded.fix_eq _ _ _
  have ok (i) : ∀ j (hj : j < i) (sj : s ≤ j),
      R hj (t j sj) (t i (sj.trans hj.le)) := by
    induction i using wf.induction with
    | h i ih =>
      intro j hj sj
      have si := sj.trans_lt hj
      have old : ∀ k (hk : k < i) (sk : s ≤ k) l (kl : k < l) (_ : l < i),
          R kl (t k sk) (t l (sk.trans kl.le)) :=
        fun k _ sk l kl hl => ih l hl k kl sk
      rw [eq i]
      unfold go
      rw [dif_neg si.ne,dif_pos old]
      exact (advance i si (fun j _ => t j) old).choose_spec j hj sj
  refine ⟨t,?_,fun i si j ij => ok j i ij si⟩
  rw [eq s]
  simp [go]

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn

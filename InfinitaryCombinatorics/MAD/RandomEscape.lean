import InfinitaryCombinatorics.MAD.MillerBoundedImage
import InfinitaryCombinatorics.MAD.RandomPools
import InfinitaryCombinatorics.Forcing.MadExhaustion
import InfinitaryCombinatorics.MAD.Extension

/-!
# Trimming random events while retaining a positive Miller-small image

The common open set need not cover the whole old union of events. It
covers a possibly different tail for each old set. Removing it first,
then applying the bounded-image lemma to the new positive support,
gives finite rather than merely measure-zero intersection with every
old member.
-/

namespace InfinitaryCombinatorics.Forcing.Random.MillerSeparation

open Set MeasureTheory Cardinal SetIdeal Invariants Invariants.Cichon Filter Topology
open scoped ENNReal NNReal
noncomputable section


open MADTheory

abbrev Events := ℕ → Set (ℕ → Bool)
def misses (E : Events) : SetIdeal ℕ := (Hits.is_submeasure law E).exh

variable {A : Set (Set ℕ)} {E : Events}

theorem trimmed {ε : ℝ≥0∞} (pos : ε ≠ 0)
    (size : #A < additivity nullIdeal)
    (old : ∀ a ∈ A, (misses E).Small (· ∈ a)) :
    ∃ O : Set (ℕ → Bool), IsOpen O ∧ law O < ε ∧
      ∀ a ∈ A, ∃ m : ℕ, Hits.eventUnion E (a \ Iio m) ⊆ O := by
  obtain ⟨δ,hd,tot⟩ := ENNReal.exists_pos_sum_of_countable (one_ne_zero : (1:ℝ≥0∞) ≠ 0) ℕ
  have get (a : A) (n : ℕ) : ∃ U : Set (ℕ → Bool), IsOpen U ∧
      law U < δ n ∧ ∃ m, Hits.eventUnion E (a.val \ Iio m) ⊆ U := by
    obtain ⟨r,hr,lt⟩ := exists_between (show (0:ℝ≥0∞) < δ n by exact_mod_cast hd n)
    obtain ⟨m,hm⟩ := old a.val a.property r hr
    obtain ⟨U,sub,op,sm⟩ := (Hits.eventUnion E (a.val \ Iio m)).exists_isOpen_lt_of_lt
      (δ n) (lt_of_le_of_lt hm lt)
    exact ⟨U,op,sm,m,sub⟩
  choose U op sm low using get
  obtain ⟨O,hO,hμ,h⟩ := pool size U op (fun a =>
    ((ENNReal.tsum_le_tsum fun n => (sm a n).le).trans_lt tot).trans_le le_top |>.ne) pos
  refine ⟨O,hO,hμ,fun a ha => ?_⟩
  obtain ⟨n,hn⟩ := h ⟨a,ha⟩
  obtain ⟨m,hm⟩ := low ⟨a,ha⟩ n
  exact ⟨m,hm.trans hn⟩

theorem escape (meas : ∀ i, MeasurableSet (E i)) (p : (misses E).IsProper)
    (size : #A < additivity nullIdeal)
    (old : ∀ a ∈ A, (misses E).Small (· ∈ a)) (f : ℕ → List ℕ) :
    ∃ b : Set ℕ, b.Infinite ∧ b ∈ Orthogonal A ∧
      Positive (misses E) b ∧ MadMiller.trace.Small (· ∈ f '' b) := by
  have nz : law (Hits.recur E Set.univ) ≠ 0 :=
    fun e => p ((Hits.exh_iff law meas _).mpr e)
  obtain ⟨O,ho,lo,tail⟩ := trimmed nz size old
  let F (i : ℕ) := E i \ O
  let s := {i | (F i).Nonempty}
  have mf (i) : MeasurableSet (F i) := (meas i).diff ho.measurableSet
  have pos : Positive (misses F) s := by
    intro neg
    have zero := (Hits.exh_iff law mf s).mp neg
    have sub : Hits.recur E Set.univ ⊆ O ∪ Hits.recur F s := by
      intro x hx
      apply or_iff_not_imp_left.mpr
      intro out
      refine mem_iInter.mpr fun n => ?_
      obtain ⟨i,hi,h⟩ := mem_iUnion₂.mp (mem_iInter.mp hx n)
      exact mem_iUnion₂.mpr ⟨i,⟨⟨x,h,out⟩,hi.2⟩,h,out⟩
    apply lo.not_ge
    exact (measure_mono sub).trans ((measure_union_le _ _).trans_eq (by rw [zero,add_zero]))
  obtain ⟨b,sub,big,hb⟩ := bounded_image (Hits.is_submeasure law F) (Hits.lower_sc law F) pos f
  refine ⟨b,fun fin => big ((Hits.is_submeasure law F).finite_exh fin),?_,?_,hb⟩
  · intro a ha
    obtain ⟨m,hm⟩ := tail a ha
    apply (finite_Iio m).subset
    intro i hi
    obtain ⟨x,hx,hxo⟩ := sub hi.1
    exact Classical.byContradiction fun no =>
      hxo (hm (mem_iUnion₂.mpr ⟨i,⟨hi.2,no⟩,hx⟩))
  · intro small
    apply big
    intro r hr
    obtain ⟨n,hn⟩ := small r hr
    refine ⟨n,(measure_mono ?_).trans hn⟩
    intro x hx
    obtain ⟨i,hi,h⟩ := mem_iUnion₂.mp hx
    exact mem_iUnion₂.mpr ⟨i,hi,h.1⟩

end
end InfinitaryCombinatorics.Forcing.Random.MillerSeparation

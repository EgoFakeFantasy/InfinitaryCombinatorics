import Formalizations.MeetingMADBoundary.Completed
import InfinitaryCombinatorics.MAD.PositiveDiagonal

namespace Formalizations.MeetingMADBoundary
open Set Cardinal InfinitaryCombinatorics InfinitaryCombinatorics.Invariants
open InfinitaryCombinatorics.MADTheory InfinitaryCombinatorics.SetIdeal
open InfinitaryCombinatorics.Forcing

variable {α : Type} [LinearOrder α]

/-- Final-family first-exit support at one actual nofork coordinate.
Finiteness follows from the ordinary generated ideal, rather than any
bound on the full family. -/
theorem ActualForkTree.cohort_at_finitely_many {E : Set (Set ℕ)} (ha : ADFamily E)
    (T : ActualForkTree α E) (b : Bool) (s : List Bool)
    (t : Set.Ico (T.history s).stop (T.splitAt s)) :
    (traces E (T.held s \ chosen T.cut (T.history (b :: s)).bit t.val)).Finite :=
  ideal_traces_finite ha (T.nofork_small b s t.val t.property.1 t.property.2)

/-- The small-height version of (M3), valid for the full final E.
Each actual first disagreement in the interval charges a finite
support of the opposite trace. A proper interval of size < b therefore
has < b distinct relevant actors. -/
theorem ActualForkTree.cohort_small_of_interval {E : Set (Set ℕ)} (ha : ADFamily E)
    (T : ActualForkTree α E) (s : List Bool)
    (hcard : #(Set.Ico (T.history s).stop (T.splitAt s)) < boundingNumber) :
    #(T.cohort s) < boundingNumber := by
  let I := Set.Ico (T.history s).stop (T.splitAt s)
  let F (b : Bool) (t : I) :=
    traces E (T.held s \ chosen T.cut (T.history (b :: s)).bit t.val)
  have hF (b : Bool) (t : I) : (F b t).Finite :=
    T.cohort_at_finitely_many ha b s t
  have hU (b : Bool) : #(⋃ t : I, F b t) < boundingNumber :=
    SmallUnions.uniform hcard aleph0_lt_boundingNumber.le (F b)
      aleph0_lt_boundingNumber
      (fun t => Cardinal.le_aleph0_iff_set_countable.mpr (hF b t).countable)
  have hUU : #(⋃ b : Bool, ⋃ t : I, F b t) < boundingNumber :=
    SmallUnions.belowCofinality
      ((Cardinal.mk_le_aleph0_iff.mpr (inferInstance : Countable Bool)).trans_lt
        (aleph0_lt_boundingNumber.trans_le boundingNumber_regular.2))
      aleph0_lt_boundingNumber.le _ hU
  apply (Cardinal.mk_le_mk_of_subset ?_).trans_lt hUU
  intro a ham
  obtain ⟨hea,hi,b,t,ht0,ht1,hd⟩ := ham
  let a' : E := ⟨a,hea⟩
  let j : I := ⟨t,ht0,ht1⟩
  refine mem_iUnion.mpr ⟨b,mem_iUnion.mpr ⟨j,hea,?_⟩⟩
  have hdis := chosen_opposite T.cut hd.2.2.2 hd.2.2.1
  have hf := T.terminal_follows a' t hd.2.1
  intro hn
  apply hi
  apply (hn.union hf).subset
  intro z hz
  by_cases h : z ∈ chosen T.cut (T.terminal a').bit t
  · exact Or.inl ⟨⟨hz.1,fun h' => Set.disjoint_left.mp hdis h' h⟩,hz.2⟩
  · exact Or.inr ⟨hz.2,h⟩

/-- The full splitting family is genuinely read along every actual
branch, as in the small s < b case of the original schedule. -/
def BranchSplits (D : CutSystem α) : Prop :=
  ∀ v : α → Bool, ∀ X : Set ℕ, X.Infinite →
    ∃ t, (X ∩ D t (fun i => v i.val)).Infinite ∧
      (X \ D t (fun i => v i.val)).Infinite

/-- For a small full branch, a fixed ordinary splitting family suffices
even for the completed E: collect all finite ideal supports, clear
their < b union, then use the splitting family on the cleared real. -/
theorem fullDetector_of_small_branch_splits {E : Set (Set ℕ)} (ha : ADFamily E)
    (D : CutSystem α) (hb : #α < boundingNumber) (hs : BranchSplits D) :
    FullDetector D E := by
  classical
  intro Y hY v
  by_contra! h
  have supports (t : α) : ∃ F : Set (Set ℕ), F.Finite ∧ F ⊆ E ∧
      AlmostSubset (Y \ chosen D v t) (⋃ a ∈ F, a) := h t
  choose F hfin hFE hcover using supports
  let B := ⋃ t, F t
  have hBE : B ⊆ E := iUnion_subset hFE
  have hsmall : #B < boundingNumber :=
    SmallUnions.uniform hb aleph0_lt_boundingNumber.le F aleph0_lt_boundingNumber
      (fun t => Cardinal.le_aleph0_iff_set_countable.mpr (hfin t).countable)
  obtain ⟨Z,hZ,hZi,ho⟩ := small_escape (ha.mono hBE)
    (fun h => hY (ideal_grow hBE h)) (hsmall.trans_le boundingNumber_le_almostDisjointnessNumber)
  have hfinite (t : α) : (Z \ chosen D v t).Finite := by
    have hI : InIdeal B (Y \ chosen D v t) := ⟨F t,hfin t,subset_iUnion F t,hcover t⟩
    have hI' : (generatedIdeal B).Small (fun x => x ∈ Y \ chosen D v t) := hI
    have hf : (Z ∩ (Y \ chosen D v t)).Finite :=
      (orthogonal_generated_iff.mpr ho) (Y \ chosen D v t) hI'
    exact hf.subset (fun x hx => ⟨hx.1,hZ hx.1,hx.2⟩)
  obtain ⟨t,hpos,hneg⟩ := hs v Z hZi
  cases hv : v t
  · apply hpos
    apply (hfinite t).subset
    intro x hx
    exact ⟨hx.1,by simp [chosen,hv,hx.2]⟩
  · apply hneg
    apply (hfinite t).subset
    intro x hx
    exact ⟨hx.1,by simp [chosen,hv,hx.2]⟩

/-- In the small-height case, the original ordinary splitting family
and literal private terminal labels alone supply the detector and all
actually traversed nofork cohort bounds. -/
theorem small_height_by_new_real [WellFoundedLT α] [NoMaxOrder α] [OrderBot α]
    {E : Set (Set ℕ)} (ha : ADFamily E) (D : CutSystem α)
    (hb : #α < boundingNumber) (hs : BranchSplits D)
    (Y : Set ℕ) (hp : ¬ InIdeal E Y) (terminal : E → Label α)
    (priv : ∀ a : E, ∃ t < (terminal a).stop, chosen D (terminal a).bit t = a.val)
    (follows : ∀ a : E, ∀ t < (terminal a).stop, AlmostSubset a.val (chosen D (terminal a).bit t)) :
    Sacks.ByNewReal (generatedIdeal E) := by
  let det := fullDetector_of_small_branch_splits ha D hb hs
  let T := completedTree det Y hp terminal priv follows
  apply completed_by_new_real ha det Y hp terminal priv follows
  intro s
  exact T.cohort_small_of_interval ha s
    ((Cardinal.mk_set_le (Set.Ico (T.history s).stop (T.splitAt s))).trans_lt hb)

end Formalizations.MeetingMADBoundary

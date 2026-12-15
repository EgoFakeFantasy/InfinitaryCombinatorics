import InfinitaryCombinatorics.PCF.ApproachableStationary
import InfinitaryCombinatorics.PCF.OrdinalTrichotomy
import InfinitaryCombinatorics.PCF.SingularScales
import InfinitaryCombinatorics.PCF.RowHulls
import InfinitaryCombinatorics.PCF.LocalHullComparison
import InfinitaryCombinatorics.PCF.CoveringHulls

/-!
# A common cutoff for the two-hull argument

Shelah, Sh:430, Claim 1.1. An uncountable cofinality is used to close
an initial segment of the labels. The longer row order then makes a
single such cutoff recur cofinally. We need neither a club of rows with
this cutoff nor a bound uniform on the entire sequence of labels.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {X I : Type u} {κ μ : Cardinal.{u}}

/-- Strictly close a club of initial segments under the given map. -/
theorem club_closed_below (hk : κ.IsRegular) (hu : ℵ₀ < κ) (f : Point κ → Point κ) :
    ∃ C : Set (Point κ), IsClub C ∧ ∀ δ ∈ C, ∀ i < δ, f i < δ := by
  letI := Cardinal.noMaxOrder hk.aleph0_le
  choose g hg using fun i => exists_gt (f i)
  have hc := diagonalClubHypothesis_of_small_initial_segments
    (cof_ord_toType_ne_aleph0_of_isRegular_of_aleph0_lt hk hu)
    (smallInitialSegments_ord_toType_of_isRegular hk)
    (fun i => Ici (g i)) (fun _ => PcfProject.isClub_Ici _)
  exact ⟨_,hc,fun δ hd i hi => (hg i).trans_le (hd i hi)⟩

/-- The cut is indexed by cf μ, not by the power set of a row. -/
noncomputable def rowCut (c : Point κ → Cardinal.{u}) (i : Point κ) : Cardinal.{u} :=
  ⨆ j : Iio i, c j.val

variable {c : Point μ.ord.cof → Cardinal.{u}}

theorem rowCut_lt (hc : Factors c μ) (i : Point μ.ord.cof) : rowCut c i < μ :=
  iSup_lt_of_lt_cof_ord (initial_small i) (fun j => hc.below j.val)

theorem le_rowCut {i j : Point κ} (c : Point κ → Cardinal.{u}) (h : j < i) :
    c j ≤ rowCut c i :=
  le_ciSup Cardinal.bddAbove_of_small (⟨j,h⟩ : Iio i)

/-- The row order may be any linear order of cofinality above cf μ.
Each row has its own cutoff function b. -/
theorem common_rowCut [LinearOrder X] (hm : μ.IsSingular) (hu : ℵ₀ < μ.ord.cof)
    (hc : Factors c μ) (hx : μ.ord.cof < Order.cof X)
    {b : X → Point μ.ord.cof → Cardinal.{u}} (hb : ∀ x j, b x j < μ) :
    ∃ i : Point μ.ord.cof, Nonempty (Iio i) ∧
      ∀ x : X, ∃ y ≥ x, ∀ j < i, b y j < rowCut c i := by
  classical
  have hk := isRegular_cof (isSuccLimit_ord hm.aleph0_le)
  letI := Cardinal.noMaxOrder hk.aleph0_le
  obtain ⟨r⟩ := point_nonempty hk
  obtain ⟨s,hs⟩ := exists_gt r
  have single (x : X) : ∃ i : Point μ.ord.cof, Nonempty (Iio i) ∧
      ∀ j < i, b x j < rowCut c i := by
    choose g hg using fun j => hc.tend _ (hb x j)
    obtain ⟨C,hC,h⟩ := club_closed_below hk hu g
    obtain ⟨i,hi,hle⟩ := hC.isCofinal s
    exact ⟨i,⟨⟨r,hs.trans_le hle⟩⟩,fun j hj =>
      (hg j _ le_rfl).trans_le (le_rowCut c (h i hi j hj))⟩
  choose f hf he using single
  have hco : ∃ i, ∀ x, ∃ y ≥ x, f y = i := by
    by_contra! hn
    choose d hd using hn
    obtain ⟨x,hx'⟩ := OrdinalProduct.bound_family ((mk_ord_toType _).trans_lt hx) d
    exact hd (f x) x (hx' _).le rfl
  obtain ⟨i,hi⟩ := hco
  have hne : Nonempty X := by
    obtain ⟨x,_⟩ := OrdinalProduct.bound_family
      (show #(PEmpty.{u+1}) < Order.cof X by simpa using aleph0_pos.trans (hu.trans hx))
      (fun x : PEmpty.{u+1} => (isEmptyElim x : X))
    exact ⟨x⟩
  obtain ⟨y,_,rfl⟩ := hi (Classical.arbitrary X)
  refine ⟨_,hf y,fun x => ?_⟩
  obtain ⟨z,hz,e⟩ := hi x
  exact ⟨z,hz,e ▸ he z⟩

/-- One small seed for each level, even when the cardinals are
unbounded in μ. -/
def rowSeed (C : Set (Point μ)) (ρ : Cardinal.{u}) : Set (Point μ) :=
  C ∪ {y | #(Iio y) < ρ}

theorem rowSeed_mono (C : Set (Point μ)) : Monotone (rowSeed C) :=
  fun _ _ h _ hx => Or.imp id (fun hy => lt_of_lt_of_le hy h) hx

theorem rowSeed_small {C : Set (Point μ)} (hm : μ.IsSingular)
    (hs : #C < μ) {ρ : Cardinal.{u}} (hρ : ρ < μ) : #(rowSeed C ρ) < μ := by
  obtain ⟨d,hd⟩ := initial_chart hρ.le
  have h : {y : Point μ | #(Iio y) < ρ} = range d :=
    Set.ext fun y => (hd y).symm
  unfold rowSeed
  rw [h]
  exact (mk_union_le _ _).trans_lt
    (add_lt_of_lt hm.aleph0_le hs (mk_range_le.trans_lt ((mk_ord_toType _).trans_lt hρ)))

/-- Membership at a limit seed always has a witness on an earlier
seed. Nothing is asserted about membership at a successor seed. -/
theorem rowHull_rowCut {A : Set I} {C : Set (Point μ)}
    {h : Point μ → Point μ → Point μ} {f : I → Point μ → Point μ}
    (hg : Monotone c) {i : Point μ.ord.cof} (hi : Nonempty (Iio i)) {y : Point μ}
    (hy : y ∈ rowHull h f A (rowSeed C (rowCut c i))) :
    ∃ j < i, y ∈ rowHull h f A (rowSeed C (c j)) := by
  letI := hi
  let D (j : Iio i) := rowSeed C (c j.val)
  have hd : Monotone D := fun _ _ hle => rowSeed_mono C (hg hle)
  have heq : rowSeed C (rowCut c i) ⊆ ⋃ j, D j := by
    rintro z (hz | hz)
    · obtain ⟨j⟩ := hi
      exact mem_iUnion.mpr ⟨j,Or.inl hz⟩
    by_contra hn
    exact (show #(Iio z) < rowCut c i from hz).not_ge (ciSup_le fun j =>
      le_of_not_gt fun ht => hn (mem_iUnion.mpr ⟨j,Or.inr ht⟩))
  have hy' := rowHull_mono (Subset.rfl : A ⊆ A) heq hy
  rw [rowHull_iUnion_seed hd] at hy'
  obtain ⟨j,hj⟩ := mem_iUnion.mp hy'
  exact ⟨_,j.property,hj⟩

end InfinitaryCombinatorics.PCF

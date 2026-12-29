import InfinitaryCombinatorics.MAD.PrescribedCopies
import InfinitaryCombinatorics.MAD.DepthCofinality

/-!
# Marked selector copies below the cofinality of a prescribed ultrapower

A single depth bound can serve several wide members. Count the bounds at
the cofinality of the original ultrafilter, but count only their distinct
last-depth images at cov(𝒟_fin). The ultrafilter on the original blocks
stays fixed throughout the construction.
-/

namespace InfinitaryCombinatorics.MADTheory
open Set Filter Cardinal Invariants SetIdeal

variable {C : FinSequence ℕ} {U A H : Set (Set ℕ)} {ι : Type}

namespace SelectorTree
variable (T : SelectorTree C U)

/-- A bound for separation from all different centers up to each finite depth. -/
def ControlsDepth (b : Set ℕ) (h : ℕ → ℕ) : Prop :=
  ∀ j, ∀ k ≥ h j, ∀ s ⊆ Finset.range j,
    T.c s ≠ b → Disjoint (C.block (T.n k)) (T.c s ∩ b)

/-- The least valid cutoff at each depth. -/
noncomputable def depthCutoff (inc : U ⊆ A) (ha : ADFamily A) {b : Set ℕ}
    (hb : b ∈ A) (j : ℕ) : ℕ := by
  classical
  exact Nat.find (T.depth_bound inc ha hb j)

theorem depthCutoff_spec (inc : U ⊆ A) (ha : ADFamily A) {b : Set ℕ}
    (hb : b ∈ A) : T.ControlsDepth b (T.depthCutoff inc ha hb) := by
  classical
  exact fun j => Nat.find_spec (T.depth_bound inc ha hb j)

theorem cof_germ_levels (p : FreeUltra) (large : range T.n ∈ p.val) :
    Order.cof (Germ ((T.levels p large).val : Filter ℕ) ℕ) =
      Order.cof (Germ (p.val : Filter ℕ) ℕ) := by
  have fin : FiniteToOne T.n := fun _ hs => hs.preimage T.mono.injective.injOn
  have eq : Filter.map T.n ((T.levels p large).val : Filter ℕ) = (p.val : Filter ℕ) :=
    Filter.map_comap_of_mem (f := (p.val : Filter ℕ)) (m := T.n) large
  exact (cof_germ_map_eq_of_finiteToOne _ fin).symm.trans
    (congrArg (fun u : Filter ℕ => Order.cof (Germ u ℕ)) eq)

/-- Once the gaps are given, one sparse set works for every member
controlled by any of the indicated depth functions. -/
theorem align_of_gaps (q : FreeUltra) (h : ι → ℕ → ℕ) (f : ℕ → ℕ)
    (gaps : ∀ a, {k | ∃ j, h a j ≤ k ∧ k < f j} ∈ q.val) :
    ∃ l : ℕ → ℕ, StrictMono l ∧
      ∀ x : ℕ → Bool, {j | x j = true}.Infinite → {j | x j = true} ⊆ range l →
        ∀ b, (∃ a, T.ControlsDepth b (h a)) → T.select x ⁻¹' b ∉ q.val := by
  obtain ⟨l,mono,ready⟩ := DepthAlignment.sparse_coordinates q f
  refine ⟨l,mono,?_⟩
  rintro x inf sparse b ⟨a,control⟩ hit
  have large : ∀ᶠ k in (q.val : Filter ℕ), T.select x k ∈ b := hit
  have away := (T.eventually_center_ne inf b).filter_mono q.property
  have gap : ∀ᶠ k in (q.val : Filter ℕ), ∃ j, h a j ≤ k ∧ k < f j := gaps a
  obtain ⟨k,⟨mem,ne⟩,ok,j,le,lt⟩ := ((large.and away).and (ready.and gap)).exists
  have incl : ones x k ⊆ Finset.range j := by
    intro m hm
    obtain ⟨before,one⟩ := mem_ones.mp hm
    obtain ⟨i,rfl⟩ := sparse one
    exact Finset.mem_range.mpr (lt_of_not_ge fun ge => lt.not_ge (ok i before j ge))
  exact disjoint_left.mp (control j k le _ incl ne)
    (T.select_block x k) ⟨T.select_center x k,mem⟩

end SelectorTree

namespace MarkedSelectorData
open SelectorExceptions
variable {K : Type} [TopologicalSpace K] {I : Set ℕ} {mark : U → K}
    (P : MarkedSelectorData C U I mark)

/-- A possibly shared system of depth bounds. Only members whose
widths tend to infinity require a bound. -/
theorem copies_fixed_of_depth_bounds (inc : U ⊆ A) (p : FreeUltra) (large : P.D ∈ p.val)
    (h : ι → ℕ → ℕ)
    (control : ∀ b ∈ P.tree.unboundedAt p A, ∃ a, P.tree.ControlsDepth b (h a))
    (size : #ι < Order.cof (Germ (p.val : Filter ℕ) ℕ))
    (images : #(range fun i => Ultrafilter.map (lastDepthAt (h i))
      (P.tree.levels p large).val) < covDfin)
    (small : #{b ∈ A | R0.trace C b ∈ p.val} < 𝔠) (few : #H < 𝔠) :
    Nonempty (SelectorCopies P p A H) := by
  let T := P.tree
  let q := T.levels p large
  obtain ⟨f,gaps⟩ := gaps_of_lt_cof_germ q h images
    (size.trans_eq (T.cof_germ_levels p large).symm)
  obtain ⟨l,mono,avoid⟩ := T.align_of_gaps q h f gaps
  obtain ⟨d,cont,inj,supp,finite⟩ := cantor_copy_on mono.injective
  apply P.assemble inc p large small few
  refine ⟨d,cont,inj,finite,_,T.bounded_exceptions large small inj,?_⟩
  intro x inf clean
  have sparse : {j | d x j = true} ⊆ range l :=
    (supp x).subset.trans (image_subset_range _ _)
  have many : {j | d x j = true}.Infinite := fun fin => inf ((finite x).mp fin)
  have miss (b) (hb : b ∈ A) (hit : T.select (d x) ⁻¹' b ∈ q.val) : False := by
    have high : b ∈ T.unboundedAt p A := by
      by_contra out
      exact clean ⟨b,hb,out,(T.mem_levels large _).mp hit⟩
    exact avoid _ many sparse b (control b high) hit
  refine ⟨fun b hb hit => miss b hb ((T.mem_levels large _).mpr hit),?_⟩
  intro V hV
  refine (not_inIdeal_iff (p := q) (T.select_injective (d x))).mpr miss _ ?_
  apply (T.mem_levels large _).mpr
  rw [image_preimage_eq_inter_range]
  exact inter_mem hV large

/-- Distinct ultrafilters induced by the canonical depth cutoffs. -/
noncomputable def depthImages (inc : U ⊆ A) (ha : ADFamily A)
    (p : FreeUltra) (large : P.D ∈ p.val) : Set (Ultrafilter ℕ) :=
  range fun b : P.tree.unboundedAt p A =>
    Ultrafilter.map (lastDepthAt (P.tree.depthCutoff inc ha b.property.1))
      (P.tree.levels p large).val

/-- The simpler test uses one canonical bound per wide member. -/
theorem copies_fixed_of_lt_cof_germ (inc : U ⊆ A) (ha : ADFamily A)
    (p : FreeUltra) (large : P.D ∈ p.val)
    (wide : #(P.tree.unboundedAt p A) < Order.cof (Germ (p.val : Filter ℕ) ℕ))
    (images : #(P.depthImages inc ha p large) < covDfin)
    (small : #{b ∈ A | R0.trace C b ∈ p.val} < 𝔠) (few : #H < 𝔠) :
    Nonempty (SelectorCopies P p A H) :=
  P.copies_fixed_of_depth_bounds inc p large
    (fun b : P.tree.unboundedAt p A => P.tree.depthCutoff inc ha b.property.1)
    (fun b hb => ⟨⟨b,hb⟩,P.tree.depthCutoff_spec inc ha hb.1⟩) wide images small few

theorem covDfin_le_depthImages_of_no_copies (inc : U ⊆ A) (ha : ADFamily A)
    (p : FreeUltra) (large : P.D ∈ p.val)
    (wide : #(P.tree.unboundedAt p A) < Order.cof (Germ (p.val : Filter ℕ) ℕ))
    (small : #{b ∈ A | R0.trace C b ∈ p.val} < 𝔠) (few : #H < 𝔠)
    (fail : ¬ Nonempty (SelectorCopies P p A H)) :
    covDfin ≤ #(P.depthImages inc ha p large) :=
  le_of_not_gt fun images => fail
    (P.copies_fixed_of_lt_cof_germ inc ha p large wide images small few)

end MarkedSelectorData
end InfinitaryCombinatorics.MADTheory

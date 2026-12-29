import InfinitaryCombinatorics.MAD.GermCofinality
import InfinitaryCombinatorics.Filters.Blass

/-!
# Cofinality under finite-to-one images

Lifting bounds over finite fibers works at an arbitrary filter. Applied
to a free ultrafilter it gives a common cofinality for all finite-to-one
images. The number of distinct images and the sizes of individual fibers
then control simultaneous domination.
-/

namespace InfinitaryCombinatorics.Invariants
open Set Cardinal Filter SetIdeal

private theorem lift_bound {m : ℕ → ℕ} (fin : FiniteToOne m) (g : ℕ → ℕ) :
    ∃ f : ℕ → ℕ, ∀ n, g n ≤ f (m n) := by
  choose f hf using fun k => ((fin _ (finite_singleton k)).image g).bddAbove
  exact ⟨f,fun n => hf (m n) ⟨n,rfl,rfl⟩⟩

theorem cof_germ_map_eq_of_finiteToOne (q : Filter ℕ) {m : ℕ → ℕ}
    (fin : FiniteToOne m) :
    Order.cof (Germ (Filter.map m q) ℕ) = Order.cof (Germ q ℕ) := by
  apply le_antisymm
  · obtain ⟨I,g,eq,cover⟩ := (cof_germ_isLeast q).1
    choose h bound using fun i => lift_bound fin (g i)
    refine (cof_germ_le_of_cover (Filter.map m q) h ?_).trans_eq eq
    intro f
    obtain ⟨i,hi⟩ := cover (f ∘ m)
    have le : ∀ᶠ n in q, f (m n) ≤ g i n := hi
    exact ⟨i,le.mono fun n hn => hn.trans (bound i n)⟩
  obtain ⟨I,g,eq,cover⟩ := (cof_germ_isLeast (Filter.map m q)).1
  refine (cof_germ_le_of_cover q (fun i => g i ∘ m) ?_).trans_eq eq
  intro f
  obtain ⟨h,bound⟩ := lift_bound fin f
  obtain ⟨i,hi⟩ := cover h
  have le : ∀ᶠ n in q, h (m n) ≤ g i (m n) := hi
  exact ⟨i,le.mono fun n hn => (bound n).trans hn⟩

/-- The same cofinality on any two ultrafilters with a common
finite-to-one image. -/
theorem cof_germ_eq_of_common_image {p q : Ultrafilter ℕ} {m n : ℕ → ℕ}
    (fm : FiniteToOne m) (fn : FiniteToOne n)
    (eq : Ultrafilter.map m p = Ultrafilter.map n q) :
    Order.cof (Germ (p : Filter ℕ) ℕ) = Order.cof (Germ (q : Filter ℕ) ℕ) := by
  have he : Filter.map m (p : Filter ℕ) = Filter.map n (q : Filter ℕ) :=
    congrArg Ultrafilter.toFilter eq
  rw [← cof_germ_map_eq_of_finiteToOne _ fm,he,cof_germ_map_eq_of_finiteToOne _ fn]

variable {ι : Type}

/-- Strict domination for mixed ultrafilters with individually small
fibers. The total index set may have size at least cov(𝒟_fin). -/
theorem ultra_diagonal_of_few_filters (q : ι → FreeUltra) (g : ι → ℕ → ℕ)
    (few : #(range q) < covDfin)
    (tiny : ∀ p ∈ range q, #{i | q i = p} < Order.cof (Germ (p.val : Filter ℕ) ℕ)) :
    ∃ f : ℕ → ℕ, ∀ i, {n | g i n < f n} ∈ (q i).val := by
  by_contra fail
  have cover (f : ℕ → ℕ) : ∃ i, f ≤ᶠ[((q i).val : Filter ℕ)] g i := by
    have bad : ¬ ∀ i, {n | g i n < f n} ∈ (q i).val := fun h => fail ⟨f,h⟩
    obtain ⟨i,out⟩ := not_forall.mp bad
    have hi : ∀ᶠ n in ((q i).val : Filter ℕ), ¬ g i n < f n :=
      Ultrafilter.compl_mem_iff_notMem.mpr out
    exact ⟨i,hi.mono fun _ h => le_of_not_gt h⟩
  obtain ⟨p,hp,big,_⟩ := ultraCover_cofinal_fiber q g cover few
  exact (tiny p hp).not_ge big

/-- A single function handles all the reindexed tests. Count only the
distinct pushforwards of p, which may be much fewer than the maps. -/
theorem diagonal_finiteToOne_images (p : FreeUltra) (m : ι → ℕ → ℕ)
    (fin : ∀ i, FiniteToOne (m i)) (g : ι → ℕ → ℕ)
    (few : #(range fun i => Ultrafilter.map (m i) p.val) < covDfin)
    (size : #ι < Order.cof (Germ (p.val : Filter ℕ) ℕ)) :
    ∃ f : ℕ → ℕ, ∀ i, {n | g i n < f (m i n)} ∈ p.val := by
  have tend (i) : Tendsto (m i) atTop atTop := by
    rw [← Nat.cofinite_eq_atTop]
    exact Tendsto.cofinite_of_finite_preimage_singleton ((finiteToOne_iff _).mp (fin i))
  let q (i : ι) : FreeUltra := ⟨Ultrafilter.map (m i) p.val,(tend i).mono_left p.property⟩
  have few' : #(range q) < covDfin := by
    have inj : Function.Injective (fun u : FreeUltra => u.val) := Subtype.val_injective
    rw [← Cardinal.mk_image_eq inj,← range_comp]
    exact few
  have tiny (u) (hu : u ∈ range q) :
      #{i | q i = u} < Order.cof (Germ (u.val : Filter ℕ) ℕ) := by
    obtain ⟨i,rfl⟩ := hu
    have eq : Order.cof (Germ ((q i).val : Filter ℕ) ℕ) =
        Order.cof (Germ (p.val : Filter ℕ) ℕ) :=
      cof_germ_map_eq_of_finiteToOne (p.val : Filter ℕ) (fin i)
    rw [eq]
    exact (mk_set_le _).trans_lt size
  choose h bound using fun i => lift_bound (fin i) (g i)
  obtain ⟨f,good⟩ := ultra_diagonal_of_few_filters q h few' tiny
  refine ⟨f,fun i => ?_⟩
  have le : ∀ᶠ n in (p.val : Filter ℕ), h i (m i n) < f (m i n) := good i
  exact le.mono fun n hn => (bound i n).trans_lt hn

end InfinitaryCombinatorics.Invariants

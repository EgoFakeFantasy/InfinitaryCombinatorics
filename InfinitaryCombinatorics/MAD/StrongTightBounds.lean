import InfinitaryCombinatorics.MAD.StrongTightRows
import InfinitaryCombinatorics.Invariants.Groupwise

/-!
# Cardinal bounds for strong tightness

Brendle–Guzmán–Hrušák–Raghavan, arXiv:2206.14936,
Proposition 39 and Lemma 46. For the lower bound we need neither
a partition of the ground family nor a count of all choices of
finite errors. For the extension step we thin the rows first and
diagonalize with the bounding number, without a forcing axiom.
-/

namespace InfinitaryCombinatorics.MADTheory
open Set SetIdeal Cardinal Invariants

variable {A : Set (Set ℕ)} {X : ℕ → Set ℕ}

/-- A cofinal family of small sets for inclusion modulo finite. -/
def finiteParents {A : Set (Set ℕ)} (F : Finset A) : Set ℕ :=
  ⋃ a ∈ (F : Set A), a.val

theorem finiteParents_small (F : Finset A) : InIdeal A (finiteParents F) := by
  refine ⟨Subtype.val '' (F : Set A),(Finset.finite_toSet _).image _,
    image_subset_iff.mpr (fun a _ => a.property),almostSubset_of_subset ?_⟩
  intro x hx
  obtain ⟨a,ha,mem⟩ := mem_iUnion₂.mp hx
  exact mem_iUnion₂.mpr ⟨a.val,mem_image_of_mem _ ha,mem⟩

theorem finiteParents_cofinal {b : Set ℕ} (hb : InIdeal A b) :
    ∃ F : Finset A, AlmostSubset b (finiteParents F) := by
  obtain ⟨T,fin,sub,le⟩ := hb
  have hf : (Subtype.val ⁻¹' T : Set A).Finite :=
    fin.preimage Subtype.val_injective.injOn
  refine ⟨hf.toFinset,le.trans (almostSubset_of_subset ?_)⟩
  intro x hx
  obtain ⟨a,ha,mem⟩ := mem_iUnion₂.mp hx
  exact mem_iUnion₂.mpr ⟨⟨a,sub ha⟩,hf.mem_toFinset.mpr ha,mem⟩

/-- Use the last point in any bounded trace. The value on the
finitely many infinite traces of each fixed finite union is irrelevant. -/
noncomputable def lastTrace (f : ℕ → Set ℕ) (b : Set ℕ) (n : ℕ) :=
  sSup (f n ∩ b)

theorem dominating_traces (ha : MAD A) (h : StronglyTight (generatedIdeal A))
    {f : ℕ → Set ℕ} (mem : ∀ n, f n ∈ A) (fin : FiniteToOne f) :
    Dominating (range (fun F : Finset A => lastTrace f (finiteParents F))) := by
  intro g
  let B (n : ℕ) := f n \ Iic (max n (g n))
  have hi (n) : (B n).Infinite := (ha.1.2.1 _ (mem n)).diff (finite_Iic _)
  obtain ⟨b,hb,hit⟩ := (strongly_tight_iff ha).mp h B hi f mem (fun _ => diff_subset) fin
  obtain ⟨F,hF⟩ := finiteParents_cofinal hb
  obtain ⟨k,hk⟩ := hF.bddAbove
  obtain ⟨l,hl⟩ := (fin _ (ideal_traces_finite ha.1.2 (finiteParents_small F))).bddAbove
  refine ⟨_,mem_range_self F,max k l + 1,fun n hn => ?_⟩
  obtain ⟨x,⟨hx,hx'⟩,xb⟩ := hit n
  have late : max n (g n) < x := lt_of_not_ge hx'
  have inF : x ∈ finiteParents F := by
    by_contra out
    have le : x ≤ k := hk (show x ∈ b \ finiteParents F from ⟨xb,out⟩)
    omega
  have tr : (f n ∩ finiteParents F).Finite := by
    by_contra inf
    have le : n ≤ l := hl (show n ∈ f ⁻¹' traces A (finiteParents F) from
      ⟨mem n,by rwa [inter_comm]⟩)
    omega
  exact (le_max_right _ _).trans (late.le.trans (le_csSup tr.bddAbove ⟨hx,inF⟩))

/-- Proposition 39. One function per finite set of parents,
rather than one per element of the possibly larger generated ideal. -/
theorem dominating_le_strong (ha : R0.AlmostDisjoint A) (h : StronglyTight (generatedIdeal A)) :
    dominatingNumber ≤ #A := by
  haveI : Infinite A := ha.1.to_subtype
  let f := ha.1.natEmbedding _
  have inj : Function.Injective (fun n => (f n).val) :=
    Subtype.val_injective.comp f.injective
  have dom := dominating_traces (tight_of_strong ha h).weaklyTight.mad h
    (fun n => (f n).property) (fun _ fin => fin.preimage inj.injOn)
  exact (minimumSize_le dom).trans (mk_range_le.trans_eq (mk_finset_of_infinite A))

/-- Lemma 46 with the bounding-number threshold. After thinning,
for each old member there are only finitely many uncontrolled rows.
In the remaining rows the last intersection points can be bounded
simultaneously modulo finitely many exceptions per old member. -/
theorem strong_escape (ha : ADFamily A) (hb : #A < boundingNumber)
    (hx : StrongTest (generatedIdeal A) X) :
    ∃ b ⊆ (⋃ n, X n), b.Infinite ∧ b ∈ Orthogonal A ∧ ∀ n, (X n ∩ b).Nonempty := by
  obtain ⟨Y,rows,thin⟩ := thin_strong_test ha hx
  obtain ⟨g,hg⟩ := bounding_of_card_lt hb (fun a : A => lastTrace Y a.val)
  choose x mem high using fun n => (rows n).2.exists_gt (max n (g n))
  refine ⟨range x,range_subset_iff.mpr (fun n =>
    mem_iUnion.mpr ⟨n,(rows n).1 (mem n)⟩),?_,?_,fun n =>
    ⟨x n,(rows n).1 (mem n),mem_range_self n⟩⟩
  · intro hf
    obtain ⟨k,hk⟩ := hf.bddAbove
    exact not_lt_of_ge (hk (mem_range_self k)) ((le_max_left _ _).trans_lt (high k))
  intro a hm
  obtain ⟨k,hk⟩ := hg ⟨a,hm⟩
  have fin := thin a (inIdeal_of_mem hm)
  apply (((finite_Iio k).union fin).image x).subset
  rintro _ ⟨⟨n,rfl⟩,mem'⟩
  refine mem_image_of_mem x (or_iff_not_imp_left.mpr fun early => ?_)
  intro small
  have low : x n ≤ g n := (le_csSup small.bddAbove
    (show x n ∈ Y n ∩ a from ⟨mem n,mem'⟩)).trans (hk n (le_of_not_gt early))
  exact not_lt_of_ge low ((le_max_right _ _).trans_lt (high n))

theorem strong_escape_p (ha : ADFamily A) (hp : #A < pseudoIntersectionNumber)
    (hx : StrongTest (generatedIdeal A) X) :
    ∃ b ∈ Orthogonal A, ∀ n, (X n ∩ b).Nonempty := by
  have lt := hp.trans_le (tower_bounds.1.trans (tower_bounds.2.trans distributivity_le_bounding))
  obtain ⟨b,_,_,ho,h⟩ := strong_escape ha lt hx
  exact ⟨b,ho,h⟩

end InfinitaryCombinatorics.MADTheory

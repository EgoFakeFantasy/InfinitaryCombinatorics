import InfinitaryCombinatorics.PCF.CoverCharacterization
import InfinitaryCombinatorics.PCF.SingularScales

/-! # Strict covers at a singular base under SSH

The cutoff on the blocks is the singular cardinal itself. Use a cofinal
sequence of regular block sizes and the global single-block theorem.
This includes cf μ = ω and multiplicity two. The converse needs only
one pair of cutoffs at each singular cardinal.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {X : Type u} {μ θ σ : Cardinal.{u}}

/-- The same family handles every test size below μ, with no uniform
bound below μ on the cardinalities of the blocks. -/
theorem ShelahStrong.singular_blocks (h : ShelahStrong.{u}) (hx : #X = μ)
    (hm : μ.IsSingular) :
    ∃ P : Set (Set X), #P ≤ Order.succ μ ∧ (∀ B ∈ P, #B < μ) ∧
      ∀ S : Set X, #S < μ → ∃ B ∈ P, S ⊆ B := by
  obtain ⟨a, _, ha, _, _, _⟩ := singular_scale hm
  have blocks (i) : ∃ P : Set (Set X), #P ≤ Order.succ μ ∧ (∀ B ∈ P, #B ≤ a i) ∧
      ∀ S : Set X, #S ≤ a i → ∃ B ∈ P, S ⊆ B := by
    have lt := (ha.below i).trans_eq hx.symm
    have inf := (ha.regular i).aleph0_le
    have cov := h.ssh_single_block inf lt
    rw [hx] at cov
    exact (cover_iff_blocks inf lt.le).mp cov
  choose P size small cover using blocks
  refine ⟨⋃ i, P i, union_size (hm.aleph0_le.trans (Order.le_succ _))
    ((mk_ord_toType _).trans_le (hm.cof_ord_lt.le.trans (Order.le_succ _))) size, ?_, ?_⟩
  · intro B m
    obtain ⟨i, hi⟩ := mem_iUnion.mp m
    exact (small i B hi).trans_lt (ha.below i)
  intro S hs
  obtain ⟨i, hi⟩ := ha.tend _ hs
  obtain ⟨B, m, sub⟩ := cover i S (hi i le_rfl).le
  exact ⟨B, mem_iUnion.mpr ⟨i, m⟩, sub⟩

/-- Exact equality throughout the nontrivial strict window, even at the
right endpoint θ = μ. The lower bound is the existing PCF escape theorem. -/
theorem ShelahStrong.singular_cov_pp (h : ShelahStrong.{u}) (hx : #X = μ)
    (hm : μ.IsSingular) (hσ : 1 < σ) (lo : σ ≤ μ.ord.cof)
    (hi : μ.ord.cof < θ) (ht : θ ≤ μ) :
    strictCov X μ θ σ = Order.succ μ ∧ ppGammaStrict μ θ σ = Order.succ μ := by
  have lower := ppGammaStrict_lower hm lo hi
  have middle := pp_le_strictCov hx ht hσ
  have upper : strictCov X μ θ σ ≤ Order.succ μ := by
    obtain ⟨P, size, small, cov⟩ := h.singular_blocks hx hm
    refine (strictCov_spec ht hσ).2 ⟨P, size, small, fun S hs => ?_⟩
    obtain ⟨B, m, sub⟩ := cov S (hs.trans_le ht)
    exact ⟨{B}, singleton_subset_iff.mpr m, by simpa using hσ, by simpa using sub⟩
  exact ⟨le_antisymm upper (lower.trans middle), le_antisymm (middle.trans upper) lower⟩

theorem shelahStrong_iff_strict_single :
    ShelahStrong.{u} ↔ ∀ μ : Cardinal.{u}, μ.IsSingular →
      strictCov (Point μ) μ (Order.succ μ.ord.cof) 2 = Order.succ μ := by
  have two : (2 : Cardinal.{u}) ≤ ℵ₀ := by simp
  constructor
  · intro h μ hm
    have inf := (isRegular_cof (isSuccLimit_ord hm.aleph0_le)).aleph0_le
    exact (h.singular_cov_pp (mk_ord_toType μ) hm one_lt_two (two.trans inf)
      (Order.lt_succ _) (Order.succ_le_iff.mpr hm.cof_ord_lt)).1
  intro h μ hm
  refine le_antisymm ?_ (ppAt_bounds hm le_rfl).1
  rw [← ppGammaStrict_cof hm]
  exact (ppGammaStrict_mono μ le_rfl two).trans
    ((pp_le_strictCov (mk_ord_toType μ) (Order.succ_le_iff.mpr hm.cof_ord_lt)
      one_lt_two).trans_eq (h μ hm))

/-- A failure of the inclusion formula at any one test size detects
failure of SSH. Conversely the formula at cofinality already suffices. -/
theorem shelahStrong_iff_inclusion :
    ShelahStrong.{u} ↔ ∀ (X : Type u) (μ : Cardinal.{u}), ℵ₀ ≤ μ → μ < #X →
      Order.cof (FixedSets X μ) = if (#X).ord.cof ≤ μ then Order.succ #X else #X := by
  constructor
  · exact fun h _ _ => h.ssh_inclusion_cof
  intro h μ hm
  have inf := (isRegular_cof (isSuccLimit_ord hm.aleph0_le)).aleph0_le
  have ht := hm.cof_ord_lt.trans_eq (mk_ord_toType μ).symm
  have e := h (Point μ) _ inf ht
  rw [mk_ord_toType, ite_eq_left le_rfl] at e
  exact le_antisymm ((ppAt_le_fixedSets_cof inf hm hm.cof_ord_lt
    (mk_ord_toType μ).ge).trans_eq e) (ppAt_bounds hm le_rfl).1

end InfinitaryCombinatorics.PCF

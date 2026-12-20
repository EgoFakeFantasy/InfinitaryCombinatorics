import InfinitaryCombinatorics.InnerModel.InclusionSentence
import InfinitaryCombinatorics.InnerModel.NativeCover
import InfinitaryCombinatorics.InnerModel.SmallCofinality
import InfinitaryCombinatorics.PCF.SingularBlockCover

/-! # Reading the minimum cofinal family

Transfer first the least size of a cofinal family of sets of size at
most μ. The existing padding theorem then identifies this minimum with
the cofinality of the poset of sets of size exactly μ.
-/

noncomputable section
namespace InfinitaryCombinatorics.DoddJensen
open Set Cardinal
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.Model.SmallGraph
open InfinitaryCombinatorics.Jensen InfinitaryCombinatorics.Constructible
open InfinitaryCombinatorics.Jensen.Square
open InfinitaryCombinatorics.Constructible.Universe
universe u
open PCF
variable {κ μ τ : Cardinal.{u}}

theorem minimumBlocks_iff (hm : ℵ₀ ≤ μ) (hk : μ ≤ κ) :
    MinimumBlocks (pairs zf) (ordinals.val κ.ord) (ordinals.val μ.ord)
      (ordinals.val τ.ord) ↔ Order.cof (FixedSets (Point κ) μ) = τ := by
  have le := hk.trans_eq (mk_ord_toType κ).symm
  have spec := covSize_spec (X := Point κ) (κ := μ) le_rfl one_lt_two
  rw [fixedSets_cof hm le]
  constructor
  · rintro ⟨upper, lower⟩
    refine le_antisymm (spec.2 ((blocks_iff hm hk).mp upper)) ?_
    obtain ⟨P, p, h⟩ := (cover_iff_blocks hm le).mp spec.1
    have low := lower (family P) ((blockFamily_iff P).mpr ⟨p, h⟩).2
    have e := ((Presents.ordinal _).le_iff (familyPresentation P)).mp low
    rw [mk_ord_toType] at e
    exact e.trans p
  intro e
  refine ⟨(blocks_iff hm hk).mpr (e ▸ spec.1), ?_⟩
  intro Q h
  have eq := family_read (θ := κ.ord) (F := Q) (fun x m => (h.1 x m).1)
  rw [← eq] at h ⊢
  let P := {Y : Set (Point κ) | V.mem (subset Y) Q}
  have self : #P ≤ #P := le_rfl
  have cov := (blockFamily_iff (μ := μ) (ν := #P) P).mp
    ⟨((familyPresentation P).bound_iff _).mpr self, h⟩
  apply ((Presents.ordinal _).le_iff (familyPresentation P)).mpr
  rw [mk_ord_toType, ← e]
  exact spec.2 ((cover_iff_blocks hm le).mpr ⟨P, cov⟩)

theorem inclusion_points_iff :
    V.{u}.SatisfiesSentence inclusion ↔ ∀ κ μ : Cardinal.{u}, ℵ₀ ≤ μ → μ < κ →
      Order.cof (FixedSets (Point κ) μ) = if κ.ord.cof ≤ μ then Order.succ κ else κ := by
  rw [inclusion_iff_models zf]
  constructor
  · intro h κ μ hm mk
    have inf := ordinals.infinite (hm.trans mk.le)
    have lim := ZF.infiniteCardinal_isLimitOrdinal zf (pairs zf) ordinals.omega
      (ZF.omega_cardinal_l (pairs zf) zf ordinals.omega) inf
    have v := h _ _ _ _ _ ordinals.omega (nativeUncountable (hm.trans_lt mk))
      (ordinals.infinite hm) (ordinals.into (ord_lt_ord.mpr mk))
      ((cofinality_iff lim).mpr rfl) (hartogs κ)
    split
    · next le => exact (minimumBlocks_iff hm mk.le).mp (v.1 (ordinals.le.mpr (ord_le_ord.mpr le)))
    · next lt =>
        exact (minimumBlocks_iff hm mk.le).mp (v.2 (ordinals.into (ord_lt_ord.mpr (lt_of_not_ge lt))))
  intro h w a b d t hw ck cm ba cf next
  obtain rfl := hw.eq_l zf.1 ordinals.omega
  obtain ⟨κ, rfl⟩ := initial ck.1
  obtain ⟨μ, rfl⟩ := initial cm.1
  obtain rfl := cofinality_read cf
  have hm := card_le_iff.mp cm.2
  rw [← ord_aleph0, card_ord, card_ord] at hm
  have mk := ord_lt_ord.mp (ordinals.lt.mp ba)
  rw [unique_hartogs next (hartogs κ)]
  have e := h κ μ hm mk
  exact ⟨fun le => (minimumBlocks_iff hm mk.le).mpr
    (e.trans (ite_eq_left (ord_le_ord.mp (ordinals.le.mp le)))),
    fun lt => (minimumBlocks_iff hm mk.le).mpr
      (e.trans (ite_eq_right (ord_lt_ord.mp (ordinals.lt.mp lt)).not_ge))⟩

theorem inclusion_ssh_iff : V.{u}.SatisfiesSentence inclusion ↔ ShelahStrong.{u} := by
  rw [inclusion_points_iff]
  constructor
  · intro h κ hk
    have inf := (isRegular_cof (isSuccLimit_ord hk.aleph0_le)).aleph0_le
    have e := h κ _ inf hk.cof_ord_lt
    rw [ite_eq_left le_rfl] at e
    exact le_antisymm ((ppAt_le_fixedSets_cof inf hk hk.cof_ord_lt
      (mk_ord_toType κ).ge).trans_eq e) (ppAt_bounds hk le_rfl).1
  intro h κ μ hm mk
  have e := h.ssh_inclusion_cof hm (mk.trans_eq (mk_ord_toType κ).symm)
  rwa [mk_ord_toType] at e

theorem inclusion_native_iff :
    V.{u}.SatisfiesSentence inclusion ↔ ∀ (X : Type u) (μ : Cardinal.{u}), ℵ₀ ≤ μ → μ < #X →
      Order.cof (FixedSets X μ) = if (#X).ord.cof ≤ μ then Order.succ #X else #X :=
  inclusion_ssh_iff.trans shelahStrong_iff_inclusion

end InfinitaryCombinatorics.DoddJensen

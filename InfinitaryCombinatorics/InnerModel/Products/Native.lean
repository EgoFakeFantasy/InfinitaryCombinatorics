import InfinitaryCombinatorics.InnerModel.Products.ReadScale

/-! # From the internal scale to every given ideal, and back

For the forward direction we enlarge the ideal of bounded labels.
Thus the native true cofinality concerns the original product and the
original proper ideal, even when some of the factors are small.
-/

noncomputable section
namespace InfinitaryCombinatorics.DoddJensen.Products
open Set Cardinal
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.Model.SmallGraph
open InfinitaryCombinatorics.Jensen InfinitaryCombinatorics.Constructible
open InfinitaryCombinatorics.Jensen.Square
open InfinitaryCombinatorics.Constructible.Universe
universe u
open PCF PcfProject

theorem tcfOfSentence (h : V.{u}.SatisfiesSentence tails)
    {μ : Cardinal.{u}} {X : Type u} {a : X → Cardinal.{u}} {J : PcfProject.Ideal X}
    (hm : μ.IsSingular) (hi : #X < μ) (hr : ∀ i, (a i).IsRegular)
    (below : ∀ i, a i < μ) (proper : J.IsProper)
    (sees : ∀ ξ < μ, J.Eventually fun i => ξ < a i) :
    HasTrueCofinality (frame a J) (length (Order.succ μ)) := by
  have co : ∀ ξ < μ, ∃ i, ξ < a i := by
    intro ξ lt
    by_contra! bound
    exact proper (J.subset_small (sees ξ lt) fun i _ => (bound i).not_gt)
  have le : (boundedTags a hm.pos).Le J := by
    rintro P ⟨ξ, lt, bound⟩
    exact J.subset_small (sees ξ lt) fun i hi => (bound i hi).not_gt
  obtain ⟨e⟩ := presentType X
  have lim := ZF.infiniteCardinal_isLimitOrdinal zf (pairs zf) ordinals.omega
    (ZF.omega_cardinal_l (pairs zf) zf ordinals.omega) (ordinals.infinite hm.aleph0_le)
  have ht := isRegular_succ hm.aleph0_le
  have tcf := (value_iff e hm hr below co ht).mp ((tails_iff_models zf).mp h
    _ _ _ _ _ _ ordinals.omega (ordinals.cardinal μ) ((cofinality_iff lim).mpr rfl)
    (ordinals.into (ord_lt_ord.mpr hm.cof_ord_lt)) (hartogs μ) (e.smaller_iff.mpr hi)
    (labels_of_regular e hr below) ((unbounded_iff e).mpr co))
  obtain ⟨s⟩ := strict_scale_of_tcf hr tcf ht
  exact tcf_of_scale a ht ((s.withLargerIdeal J le).toScale proper)

theorem tails_native_iff : V.{u}.SatisfiesSentence tails ↔ ShelahStrong.{u} := by
  constructor
  · exact fun h => shelahStrong_iff_all_tails.mpr fun _ _ _ _ => tcfOfSentence h
  intro ssh
  apply (tails_iff_models zf).mpr
  intro w k d t A a hw ck cf dk next small lab unb
  obtain rfl := hw.eq_l zf.1 ordinals.omega
  obtain ⟨μ, rfl⟩ := initial ck
  obtain rfl := cofinality_read cf
  obtain ⟨_, seq⟩ := cf.hasCofinalSequence
  have inf := omega0_le_ord.mp (ordinals.le.mp
    (ordinals.omega.subset_limitOrdinal (ZF.modelsKP zf) seq.isLimitOrdinal))
  have hm : μ.IsSingular := ⟨inf, (ord_lt_ord.mp (ordinals.lt.mp dk)).ne⟩
  obtain ⟨X, ⟨e⟩⟩ := present A
  obtain ⟨b, hr, below, rfl⟩ := labels_read e lab
  have co := (unbounded_iff e).mp unb
  rw [unique_hartogs next (hartogs μ)]
  exact (value_iff e hm hr below co (isRegular_succ hm.aleph0_le)).mpr
    (ssh.tcf_of_tails hm (e.smaller_iff.mp small) hr below (properTags hm.pos co)
      (seesTags hm.pos))

theorem sshOfScales (no : ¬ HasInnerMeasurable.{u}) : ShelahStrong.{u} :=
  tails_native_iff.mp (FirstOrderSemantics.sound_l (nativeModels no) tails_derives)

end InfinitaryCombinatorics.DoddJensen.Products

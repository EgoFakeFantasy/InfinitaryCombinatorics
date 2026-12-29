import InfinitaryCombinatorics.MAD.ModuloPseudo
import InfinitaryCombinatorics.MAD.ActiveGenerators
import Mathlib.Order.Preorder.PairwiseChain

/-!
# Maximal families with a second ideal constraint

If every J-positive set contains an L-small J-positive subset, maximal
families modulo J can be built entirely inside L. The same restriction
is compatible with literal refinement of every positive target under 𝔭 = 𝔠.
-/

namespace InfinitaryCombinatorics.MADTheory
open Set SetIdeal Cardinal Invariants

/-- The L-small conditions are dense among the J-positive sets, by inclusion. -/
def DenseSmall (J L : SetIdeal ℕ) : Prop :=
  ∀ X, Positive J X → ∃ Y ⊆ X, Positive J Y ∧ L.Small (· ∈ Y)

namespace DenseSmall
variable {J L : SetIdeal ℕ}

/-- Lift an ordinary seed by finite blocks and thin each member. The
thinned sets are still infinite, so finite intersections prevent collisions. -/
private theorem seed (dense : DenseSmall J L) (hj : Admissible J) (hf : FSigma J)
    {M : Set (Set ℕ)} (ad : ADFamily M) :
    ∃ B : Set (Set ℕ), #B = #M ∧ ADFamily B ∧ ADMod J B ∧ SmallFamily L B := by
  obtain ⟨f,fin,_,liftAD⟩ := adMod_blocks_of_fsigma hf hj
  have live := (liftAD M ad).1
  choose g sub pos small using fun a : M =>
    dense _ (live.1 _ (mem_image_of_mem (Set.preimage f) a.property))
  have inf (a : M) : (g a).Infinite := fun ht => pos a (hj.finite_small ht)
  have thin (a b : M) (ne : a ≠ b) : (g a ∩ g b).Finite := by
    have both := fin _ (ad.2 _ a.property _ b.property (fun eq => ne (Subtype.ext eq)))
    exact both.subset fun _ m => ⟨sub a m.1,sub b m.2⟩
  have inj : Function.Injective g := by
    intro a b eq
    by_contra ne
    have ht := thin a b ne
    rw [← eq,inter_self] at ht
    exact inf a ht
  have ordinary : ADFamily (range g) := by
    refine ⟨forall_mem_range.mpr inf,?_⟩
    rintro _ ⟨a,rfl⟩ _ ⟨b,rfl⟩ ne
    exact thin a b (fun eq => ne (congrArg g eq))
  refine ⟨range g,?_,ordinary,⟨forall_mem_range.mpr pos,?_⟩,forall_mem_range.mpr small⟩
  · simpa only [lift_id] using! mk_range_eq_of_injective inj
  exact fun a ha b hb ne => hj.finite_small (ordinary.2 a ha b hb ne)

/-- Extend a prescribed seed without losing the smallness constraint. -/
theorem extend (dense : DenseSmall J L) {B : Set (Set ℕ)} (ad : ADMod J B)
    (small : SmallFamily L B) :
    ∃ A, B ⊆ A ∧ MaximalMod J A ∧ SmallFamily L A := by
  let Q := {D | ADMod J D ∧ SmallFamily L D}
  have hub : ∀ c ⊆ Q, IsChain (· ⊆ ·) c → c.Nonempty → ∃ D ∈ Q, ∀ E ∈ c, E ⊆ D := by
    intro c hc chain _
    have pair : (⋃₀ c).Pairwise (fun a b => J.Small (· ∈ (a ∩ b : Set ℕ))) :=
      chain.pairwise_sUnion.mpr fun _ hd _ ha _ hb ne => (hc hd).1.2 _ ha _ hb ne
    refine ⟨⋃₀ c,⟨⟨?_,fun _ ha _ hb ne => pair ha hb ne⟩,?_⟩,fun _ h => subset_sUnion_of_mem h⟩
    · rintro a ⟨D,hd,ha⟩
      exact (hc hd).1.1 a ha
    rintro a ⟨D,hd,ha⟩
    exact (hc hd).2 a ha
  obtain ⟨A,inc,max⟩ := zorn_subset_nonempty Q hub B ⟨ad,small⟩
  refine ⟨A,inc,⟨max.1.1,?_⟩,max.1.2⟩
  intro X hx
  obtain ⟨Y,sub,pos,sm⟩ := dense X hx
  by_contra miss
  have thin (a) (ha : a ∈ A) : J.Small (· ∈ (Y ∩ a : Set ℕ)) := by
    have t : J.Small (· ∈ (X ∩ a : Set ℕ)) := by_contra fun h => miss ⟨a,ha,h⟩
    exact J.subset_small t fun _ m => ⟨sub m.1,m.2⟩
  have good : insert Y A ∈ Q :=
    ⟨max.1.1.insert pos thin,forall_mem_insert.mpr ⟨sm,max.1.2⟩⟩
  have mem : Y ∈ A := max.2 good (subset_insert _ _) (mem_insert _ _)
  exact pos (by simpa only [inter_self] using thin Y mem)

theorem exists_maximalMod (dense : DenseSmall J L) (hj : Admissible J) (hf : FSigma J) :
    ∃ A, MaximalMod J A ∧ #A = 𝔠 ∧ SmallFamily L A := by
  obtain ⟨M,hm,card⟩ := spectrum_max.1
  obtain ⟨B,eq,_,ad,small⟩ := dense.seed hj hf hm.1.2
  obtain ⟨A,inc,max,sm⟩ := dense.extend ad small
  refine ⟨A,max,le_antisymm ?_ ((eq.trans card).ge.trans (mk_le_mk_of_subset inc)),sm⟩
  simpa only [mk_set,mk_nat,two_power_aleph0] using mk_set_le A

/-- The ordinary AD recursion carries positivity and smallness as a
pairwise relation on an infinite family. No stage needs a closure property of L. -/
theorem exists_ordinary_completelySeparableMod (dense : DenseSmall J L) (hj : Admissible J)
    (hf : FSigma J) (pc : pseudoIntersectionNumber = 𝔠) :
    ∃ A, ADFamily A ∧ CompletelySeparableMod J A ∧ SmallFamily L A := by
  obtain ⟨M,hm,cnt⟩ := countable_seed
  obtain ⟨D,card,ordinary,ad,small⟩ := dense.seed hj hf hm.2
  have inf : D.Infinite := infinite_coe_iff.mp (aleph0_le_mk_iff.mp
    ((aleph0_le_mk_iff.mpr hm.1.to_subtype).trans_eq card.symm))
  have size : #D < 𝔠 := card.trans_lt (cnt.le_aleph0.trans_lt aleph0_lt_continuum)
  let R (a : Set ℕ) (_ : Set ℕ) := Positive J a ∧ L.Small (· ∈ a)
  have good {B : Set (Set ℕ)} (many : B.Infinite) (pair : B.Pairwise R)
      (a) (mem : a ∈ B) : Positive J a ∧ L.Small (· ∈ a) := by
    obtain ⟨b,hb,ne⟩ := many.exists_notMem_finite (finite_singleton a)
    exact pair mem hb (fun eq => ne eq.symm)
  let P (X : Set ℕ) (A : Set (Set ℕ)) := Positive (generatedMod J A) X → ∃ a ∈ A, a ⊆ X
  have step (X : Set ℕ) (B : Set (Set ℕ)) (hb : R0.AlmostDisjoint B)
      (pair : B.Pairwise R) (lt : #B < 𝔠) :
      ∃ b, (ADFamily (insert b B) ∧ (insert b B).Pairwise R) ∧
        ∀ A, insert b B ⊆ A → P X A := by
    by_cases hx : Positive (generatedMod J B) X
    · obtain ⟨Y,sub,pos,thin⟩ := refine_fin_inter_of_lt_p hf (lt.trans_eq pc.symm) hx
      obtain ⟨b,inc,pb,sm⟩ := dense Y pos
      have bi : b.Infinite := fun fin => pb (hj.finite_small fin)
      have orth : b ∈ Orthogonal B :=
        fun a m => (thin a m).subset fun _ z => ⟨inc z.1,z.2⟩
      refine ⟨b,⟨ad_insert_orthogonal hb.2 bi orth,?_⟩,fun _ out _ =>
        ⟨b,out (mem_insert _ _),inc.trans sub⟩⟩
      intro a m _ _ _
      rcases mem_insert_iff.mp m with rfl | m
      · exact ⟨pb,sm⟩
      exact good hb.1 pair _ m
    obtain ⟨b,mem⟩ := hb.1.nonempty
    refine ⟨b,?_,?_⟩
    · rw [insert_eq_of_mem mem]
      exact ⟨hb.2,pair⟩
    intro A inc pos
    have le : PcfProject.Ideal.Le (generatedMod J B) (generatedMod J A) :=
      generatedMod_le_iff.mpr ⟨le_generatedMod _ _,fun _ m => generatedMod_mem _ (inc (Or.inr m))⟩
    exact (hx (fun sm => pos (le _ sm))).elim
  have init : D.Pairwise R := fun a m _ _ _ => ⟨ad.1 a m,small a m⟩
  obtain ⟨A,_,ha,pair,hit⟩ := run_ad_pair (by simp only [mk_set,mk_nat,two_power_aleph0,le_refl])
    P ⟨inf,ordinary⟩ size R init step
  have live := good ha.1 pair
  have mod : ADMod J A := ⟨fun a m => (live a m).1,
    fun a m b n ne => hj.finite_small (ha.2.2 a m b n ne)⟩
  exact ⟨A,ha.2,⟨ha.1,mod.maximalMod_of_refines hit,hit⟩,fun a m => (live a m).2⟩

theorem exists_completelySeparableMod (dense : DenseSmall J L) (hj : Admissible J)
    (hf : FSigma J) (pc : pseudoIntersectionNumber = 𝔠) :
    ∃ A, CompletelySeparableMod J A ∧ SmallFamily L A := by
  obtain ⟨A,_,ha,sm⟩ := dense.exists_ordinary_completelySeparableMod hj hf pc
  exact ⟨A,ha,sm⟩

end DenseSmall
end InfinitaryCombinatorics.MADTheory

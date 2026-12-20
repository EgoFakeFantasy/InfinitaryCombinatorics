import InfinitaryCombinatorics.InnerModel.BlockAssembly

/-! # Inclusion-cofinal families at every infinite test size

Always request blocks of size μ⁺ from the core model, even when
μ = ω. Descend once by regularity. If cf κ > μ, first cover all
proper initial segments and take a union indexed by κ.
-/

noncomputable section
namespace InfinitaryCombinatorics.DoddJensen
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project
universe u
variable {M : Structure.{u}}
variable (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable {w μ κ ν θ d Y : M.Domain}

theoremₛ oneStepDown (hw : M.IsOmega w) (inf : M.IsInfiniteCardinal I w μ)
    (next : M.IsHartogsNumber I ν μ) (ht : M.IsInfiniteCardinal I w θ)
    (vt : M.MemberSubset ν θ) (cov : Blocks I Y ν θ) :
    Blocks I Y μ θ := by
  obtain_dep ⟨P, size, small, cover⟩ := cov
  have mv := (next.2 μ inf.1.1).mpr
    (ZF.exists_inclusionInjection Z I (source := μ) (fun _ h => h))
  refine assembleBlocks C hw ht size (fun B m => (small B m).1) ?_ ?_
  · exact fun B m => successorSlices C hw inf next ht.1.1 (ZF.exists_inclusionInjection Z I vt)
      (small B m).2
  rintro X sub ⟨_, j⟩
  obtainₛ _, inc := ⟪μ ↪ ν⟫ using I via (next.1.transitive μ mv)
  exact cover X sub (ZF.exists_compositionInjection Z I j inc)

theoremₛ nextBlock (hw : M.IsOmega w) (inf : M.IsInfiniteCardinal I w μ)
    (ck : M.IsCardinal I κ) (mk : M.mem μ κ) :
    ∃ ν, M.IsHartogsNumber I ν μ ∧ M.IsUncountableCardinal I w ν ∧ M.MemberSubset ν κ := by
  obtain_dep ⟨ν, next⟩ := ZF.exists_hartogsNumber Z I μ
  refine ⟨ν, next, ⟨next.isCardinal Z I, (next.2 _ (hw.isOrdinal k)).mpr inf.2⟩, ?_⟩
  rcases KP.ordinal_trichotomy_l k next.1 ck.1 with eq | vk | kv
  · exact eq ▸ fun _ h => h
  · exact ck.1.transitive ν vk
  exact (ZF.cardinal_not_le_member_l I Z ck mk ((next.2 _ ck.1).mp kv)).elim

theoremₛ inclusionSucc (hw : M.IsOmega w) (no : ¬ Im_measurable_d Z)
    (inf : M.IsInfiniteCardinal I w μ) (card : M.IsUncountableCardinal I w κ)
    (mk : M.mem μ κ) (next : M.IsHartogsNumber I θ κ) : Blocks I κ μ θ := by
  obtain_dep ⟨ν, cut, uv, vk⟩ := nextBlock C hw inf card.1 mk
  have kt := (next.2 _ card.1.1).mpr
    (ZF.exists_inclusionInjection Z I (source := κ) (fun _ h => h))
  have ht : M.IsInfiniteCardinal I w θ :=
    ⟨next.isCardinal Z I, ZF.exists_inclusionInjection Z I
      (next.1.transitive w (next.1.transitive κ kt w card.2))⟩
  exact oneStepDown C hw inf cut ht (fun z m => next.1.transitive κ kt z (vk z m))
    (coreBlocks C hw no card uv next)

theoremₛ inclusionBase (hw : M.IsOmega w) (no : ¬ Im_measurable_d Z)
    (inf : M.IsInfiniteCardinal I w μ) (card : M.IsUncountableCardinal I w κ)
    (mk : M.mem μ κ) (cf : M.IsCofinality I d κ) (md : M.mem μ d) :
    Blocks I κ μ κ := by
  have hk : M.IsInfiniteCardinal I w κ :=
    ⟨card.1, ZF.exists_inclusionInjection Z I (card.1.1.transitive w card.2)⟩
  obtain_dep ⟨ν, cut, uv, vk⟩ := nextBlock C hw inf card.1 mk
  refine assembleBlocks C hw hk
    (ZF.exists_inclusionInjection Z I (source := κ) (fun _ h => h))
    (fun a ak => card.1.1.transitive a ak) ?_ ?_
  · exact fun a ak => oneStepDown C hw inf cut hk vk (boundedCore C hw no card ak uv)
  intro X sub size
  obtain_dep ⟨b, bk, bound⟩ := (ZF.small_subset_bounded_l I Z cf sub md size).exists_bound
  obtain_dep ⟨_, seq⟩ := cf.hasCofinalSequence
  obtain_dep ⟨a, ak, ba⟩ := seq.isLimitOrdinal.2.2 b bk
  refine ⟨a, ak, ?_⟩
  intro x m
  rcases bound x m with eq | xb
  · exact eq.symm ▸ ba
  exact (card.1.1.mem ak).transitive b ba x xb

end InfinitaryCombinatorics.DoddJensen

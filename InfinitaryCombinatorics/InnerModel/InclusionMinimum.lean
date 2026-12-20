import InfinitaryCombinatorics.InnerModel.StrictLower

/-! # The two lower bounds for inclusion-cofinal families

In the low cofinality case the diagonal argument gives the jump.
In the other case counting the union already suffices.
-/

noncomputable section
namespace InfinitaryCombinatorics.DoddJensen
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project
universe u
variable {M : Structure.{u}}

variable (I : kpair_convention_l.Interpretation M) in
set_predicate MinimumBlocks / minimumBlocks_m (κ μ t) in M using I :=
  ⟪Blocks(κ,μ,t) ∧ ∀ P, CofinalBlocks(κ,μ,P) →
    Formula.satisfies_cardinalLessOrEqual_iff(t,P)⟫

variable (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable {w μ κ d t P : M.Domain}

theoremₛ singletonBound {B D ν b} (s : M.IsSingletonOf D B) (m : M.mem b ν) :
    M.CardinalLessOrEqual I D ν := by
  obtain_dep ⟨g, fn, _⟩ := ZF.exists_constantFunction Z I (source := D) m
  exact ⟨g, fn, fun x y z xz yz => ((s x).mp (fn.input_mem_of_pairMember xz)).trans
    ((s y).mp (fn.input_mem_of_pairMember yz)).symm⟩

theoremₛ inclusionLower (hw : M.IsOmega w) (inf : M.IsInfiniteCardinal I w μ)
    (ck : M.IsUncountableCardinal I w κ) (mk : M.mem μ κ)
    (cov : CofinalBlocks I κ μ P) : M.CardinalLessOrEqual I κ P := by
  obtain_dep ⟨β, card, e⟩ := ZFC.cardinal_rep_l I C P
  have inv := e.symm Z I
  obtain_dep ⟨_, bP⟩ := e
  rcases KP.ordinal_trichotomy_l k ck.1.1 card.1 with eq | kb | bk
  · exact eq.symm ▸ (show M.CardinalLessOrEqual I β P from ⟨_, bP.1⟩)
  · obtainₛ _, inc := ⟪κ ↪ β⟫ using I via (card.1.transitive κ kb)
    exact ZF.exists_compositionInjection Z I inc bP.1
  obtain_dep ⟨r, rk, reg, br, mr⟩ := ZF.common_cardinal_l I Z ck.1.1 ck.2 bk mk
  obtain_dep ⟨_, pb⟩ := inv
  obtain_dep ⟨_, bi⟩ := br
  obtain_dep ⟨_, mi⟩ := mr
  obtainₛ U, un := ⟪⋃P⟫ via Z
  have count := ZFC.infinite_union_l I C hw reg
    (ZF.exists_compositionInjection Z I pb.1 bi) un (by
      intro B bp
      obtain_dep ⟨_, j⟩ := (cov.1 B bp).2
      exact ZF.exists_compositionInjection Z I j mi)
  obtain_dep ⟨z, zw⟩ := (hw.isLimitOrdinal k).2.1
  obtain_dep ⟨_, wm⟩ := inf.2
  obtain_dep ⟨b, bm, _⟩ := wm.1.2.2 z zw
  have sub : M.MemberSubset κ U := by
    intro x xk
    obtainₛ D, s := ⟪{x}⟫ via Z
    obtain_dep ⟨B, m, db⟩ := cov.2 D (fun y h => ((s y).mp h).symm ▸ xk)
      (singletonBound C s bm)
    exact (un x).mpr ⟨B, m, db x ((s x).mpr rfl)⟩
  obtainₛ _, inc := ⟪κ ↪ U⟫ using I via sub
  obtain ⟨_, j⟩ := count
  exact (ZF.cardinal_not_le_member_l I Z ck.1 rk
    (ZF.exists_compositionInjection Z I inc j)).elim

theoremₛ inclusionJump (hw : M.IsOmega w) (ck : M.IsCardinal I κ)
    (cf : M.IsCofinality I d κ) (dm : M.MemberSubset d μ) (mk : M.mem μ κ)
    (next : M.IsHartogsNumber I t κ) (cov : CofinalBlocks I κ μ P) :
    M.CardinalLessOrEqual I t P := by
  obtain_dep ⟨ν, cut⟩ := ZF.exists_hartogsNumber Z I μ
  have dv := (cut.2 _ cf.1.1).mpr (ZF.exists_inclusionInjection Z I dm)
  have dk := ordinal_down_l k cf.1.1 ck.1 dm mk
  apply hartogsLower C next
  apply strictLower C hw ck cf dk dv (σ := d) (fun _ h => h)
  refine ⟨fun Y m => ⟨(cov.1 Y m).1, μ, mk, (cov.1 Y m).2⟩, ?_⟩
  rintro X sub ⟨i, iv, _, xi⟩
  obtain_dep ⟨_, im⟩ := (cut.2 _ (cut.1.mem iv)).mp iv
  obtain_dep ⟨Y, yp, xy⟩ := cov.2 X sub (ZF.exists_compositionInjection Z I xi im)
  have lim := (cf.isRegularCardinal Z I).isLimitOrdinal
  obtain_dep ⟨x, xd⟩ := lim.2.1
  obtain_dep ⟨a, ad, xa⟩ := lim.2.2 x xd
  obtainₛ D, s := ⟪{Y}⟫ via Z
  exact ⟨D, fun B m => ((s B).mp m).symm ▸ yp, ⟨a, ad, singletonBound C s xa⟩,
    fun z m => ⟨Y, (s Y).mpr rfl, xy z m⟩⟩

end InfinitaryCombinatorics.DoddJensen

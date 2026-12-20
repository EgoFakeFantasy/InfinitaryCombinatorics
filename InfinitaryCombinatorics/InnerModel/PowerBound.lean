import InfinitaryCombinatorics.InnerModel.CoreFamily
import YesMetaZFC.SetTheory.CollectionChoice
import YesMetaZFC.SetTheory.Card.PowerFunction
import YesMetaZFC.SetTheory.Card.Cofinality.Exponentiation

/-! # From a single-block cover to the singular cardinal calculation

For d infinite with 2^d < κ we cover ranges using blocks of size 2^d.
This works also at d = ω, without a countable-size covering lemma.
Collect the actual function spaces over the blocks. The power-function
bound in YesMetaZFC numbers each space by the same power set.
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
variable {w d κ μ θ P F : M.Domain}

include C in
theoremₛ transLE {A B D : M.Domain}
    (h : M.CardinalLessOrEqual I A B) (g : M.CardinalLessOrEqual I B D) :
    M.CardinalLessOrEqual I A D := by
  obtain ⟨_, f⟩ := h
  obtain ⟨_, j⟩ := g
  exact ZF.exists_compositionInjection Z I f j

/-- Cover all ranges by at most θ blocks of size at most μ, where
d ≤ μ ≤ 2^d ≤ θ. This allows either d or 2^d as the block size. -/
theoremₛ functionBoundOfBlocks (hw : M.IsOmega w)
    (hd : M.IsInfiniteCardinal I w d) (inf : M.IsInfiniteCardinal I w θ)
    (mu : M.IsCardinal I μ) (dm : M.MemberSubset d μ)
    (mp : M.CardinalLessOrEqual I μ P) (pt : M.CardinalLessOrEqual I P θ)
    (pow : M.IsPowerSetOf P d) (space : M.IsFunctionSpace I F d κ)
    (h : Blocks I κ μ θ) : M.CardinalLessOrEqual I F θ := by
  obtain_dep ⟨R, size, small, cover⟩ := h
  let φ : BinarySchema 1 :=
    ⟨closedₛ Formula.isFunctionSpace kpair_convention_l .newest (.bound 2) (.bound 1)⟩
  let ρ : Env M 1 := ⟨fun _ => d, fun _ => d⟩
  have read Y T : φ.denote ρ Y T ↔ M.IsFunctionSpace I T d Y :=
    readₛ Formula.satisfies_isFunctionSpace_iff I Z.1 ..
  obtain_dep ⟨_, g, fn, graph⟩ := ZFC.collect_choice_l I C φ ρ R (by
    intro Y _
    obtainₛ T, sp := ⟪d ⟶ Y⟫ using I via Z
    exact ⟨T, (read Y T).mpr sp⟩)
  obtainₛ S, ran := ⟪ranₛ(g)⟫ via Z, fn
  obtainₛ U, un := ⟪⋃S⟫ via Z
  have ss := ZF.range_size_l I Z inf.1.1 size fn ran
  have sub : M.MemberSubset F U := by
    intro f fF
    have ff := (space f).mp fF
    obtainₛ D, rg := ⟪ranₛ(f)⟫ via Z, ff
    have dk : M.MemberSubset D κ := fun z m =>
      ((rg z).mp m).elim fun _ e => ff.output_mem_of_pairMember e
    have sd := ZF.range_size_l I Z mu.1 (ZF.exists_inclusionInjection Z I dm) ff rg
    obtain_dep ⟨Y, yr, dy⟩ := cover D dk sd
    obtain_dep ⟨T, _, yt⟩ := fn.2.2 Y yr
    have target := (read Y T).mp (graph Y T yt)
    refine (un f).mpr ⟨T, (ran T).mpr ⟨Y, yt⟩, (target f).mpr ⟨ff.1, ff.2.1, ?_⟩⟩
    intro i m
    obtain_dep ⟨v, _, iv⟩ := ff.2.2 i m
    exact ⟨v, dy v ((rg v).mpr ⟨i, iv⟩), iv⟩
  obtainₛ H, allMaps := ⟪d ⟶ P⟫ using I via Z
  have hp := ZF.power_function_bound_l I Z hw hd
    (ZF.exists_inclusionInjection Z I (source := d) (fun _ h => h)) pow allMaps
  obtain_dep ⟨_, ep⟩ := mp
  obtain_dep ⟨_, idd⟩ := Structure.Equinumerous.refl Z I d
  refine transLE C (ZF.exists_inclusionInjection Z I sub)
    (ZFC.infinite_union_l I C hw inf ss un ?_)
  intro T ts
  obtain_dep ⟨Y, yt⟩ := (ran T).mp ts
  have target := (read Y T).mp (graph Y T yt)
  obtain_dep ⟨_, yi⟩ := (small Y (fn.input_mem_of_pairMember yt)).2
  obtain_dep ⟨_, yp⟩ := ZF.exists_compositionInjection Z I yi ep
  have th := ZF.exists_functionSpaceTransportInjection Z I target allMaps idd yp
  exact transLE C th (transLE C hp pt)

theoremₛ functionBound (hw : M.IsOmega w)
    (hd : M.IsInfiniteCardinal I w d) (inf : M.IsInfiniteCardinal I w θ)
    (mu : M.IsCardinalOf I μ P) (dm : M.mem d μ) (mt : M.mem μ θ)
    (pow : M.IsPowerSetOf P d) (space : M.IsFunctionSpace I F d κ)
    (h : Blocks I κ μ θ) : M.CardinalLessOrEqual I F θ := by
  obtain_dep ⟨_, ep⟩ := mu.2
  obtain_dep ⟨_, pe⟩ := mu.2.symm Z I
  have pt := ZF.exists_inclusionInjection Z I (inf.1.1.transitive μ mt)
  exact functionBoundOfBlocks C hw hd inf mu.1 (mu.1.1.transitive d dm)
    ⟨_, ep.1⟩ (transLE C ⟨_, pe.1⟩ pt) pow space h

/-- The block index is the initial ordinal of the power set, strictly
between the exponent and the base. -/
theoremₛ powerIndex (hd : M.IsCardinal I d) (hk : M.IsCardinal I κ)
    (pow : M.IsPowerSetOf P d) (lt : ¬ M.CardinalLessOrEqual I κ P) :
    ∃ μ, M.IsCardinalOf I μ P ∧ M.mem d μ ∧ M.mem μ κ := by
  obtain_dep ⟨b, card⟩ := ZFC.cardinal_rep_l I C P
  obtain ⟨_, inv⟩ := card.2.symm Z I
  have cantor := ZF.cardinalLess_powerSet Z I pow
  have db := transLE C cantor.1 ⟨_, inv.1⟩
  have mem : M.mem d b := by
    rcases hd.eq_or_mem_of_cardinalLessOrEqual Z I card.1 db with eq | m
    · exact (cantor.2 (eq.symm ▸ card.2)).elim
    exact m
  refine ⟨b, card, mem, ?_⟩
  obtain ⟨_, f⟩ := card.2
  rcases KP.ordinal_trichotomy_l k card.1.1 hk.1 with eq | bk | kb
  · exact (lt (eq ▸ (show M.CardinalLessOrEqual I b P from ⟨_, f.1⟩))).elim
  · exact bk
  exact (lt (transLE C (ZF.exists_inclusionInjection Z I (card.1.1.transitive κ kb))
    ⟨_, f.1⟩)).elim

end InfinitaryCombinatorics.DoddJensen

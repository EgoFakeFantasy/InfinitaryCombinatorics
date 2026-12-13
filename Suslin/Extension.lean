import YesMetaZFC.SetTheory.Pmax.Prep.MAPrepRel
import YesMetaZFC.SetTheory.InnerModel.GCH.Model
import YesMetaZFC.Model.SetTheory.CountableGround
import YesMetaZFC.Model.Forcing.Extension.Generic
import YesMetaZFC.SetTheory.Card.Properties.SuccessorRegularity

/-! Forcing Martin's axiom over the constructible inner model of a countable ground. -/

namespace InfinitaryCombinatorics.Suslin

open YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.SetTheory.Internal YesMetaZFC.Model.Forcing.Internal
open YesMetaZFC.SetTheory.Pmax.Prep
universe u

open YesMetaZFC.SetTheory.InnerModel

def HasMA (M : Structure.{u}) (C : M.Models ZFC) : Prop :=
  let I := kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))
  ∃ ω κ η, M.IsOmega ω ∧ M.IsHartogsNumber I κ ω ∧
    M.IsCardinalSuccessor I η κ ∧ Ma_d M I ω η

theorem ma_extension {M : Structure.{u}} (C : M.Models ZFC)
    (hg : GCH_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))))
    (e : Nat → M.Domain) (he : Function.Surjective e) :
    ∃ (N : Structure.{u}) (CN : N.Models ZFC), HasMA N CN := by
  let Z := ZFC.models_zf_l C
  let K := ZF.modelsKP Z
  let I := kp_pair_l K
  obtain ⟨ω, hw⟩ := ZF.exists_omega Z
  obtain ⟨κ, hk⟩ := ZF.exists_hartogsNumber Z I ω
  obtain ⟨f, hf⟩ := ZF.exists_identityBijection Z I ω
  have wk := (hk.2 ω (ZF.omega_cardinal_l I Z hw).1).mpr ⟨f, hf.1⟩
  have inf : M.IsInfiniteCardinal I ω κ :=
    ⟨hk.isCardinal Z I, ZF.exists_inclusionInjection Z I (hk.1.transitive.memberSubset wk)⟩
  obtain_dep ⟨P, η, F, hP, ha, hF⟩ := ZF.gch_power_l I Z hg hw inf
  obtain ⟨g, hg'⟩ := ZF.exists_identityBijection Z I κ
  have hs : M.IsCardinalSuccessor I η κ := by
    refine ⟨ha.isCardinal Z I, (ha.2 κ hk.1).mpr ⟨g, hg'.1⟩, fun b hb hkb => ?_⟩
    rcases ha.1.trichotomy Z.1 hb.1 (KP.difference_exists_d K)
        (KP.intersection_exists_d K η b) with same | lt | gt
    · exact Or.inl (Z.1.eq_of_same_members η b same)
    · exact Or.inr lt
    · exact False.elim (hb.2 κ hkb (ZF.equinumerous_of_cardinalLessOrEqual Z I
        (ZF.exists_inclusionInjection Z I (hb.1.transitive.memberSubset hkb))
        ((ha.2 b hb.1).mp gt)))
  obtain_dep ⟨R, r⟩ := ma_prep_rel_exists_l C hw hk hs hP ⟨F, hF⟩
  obtain_dep ⟨O, _, _, _, ext⟩ := ma_prep_rel_forcing_l C hw hk hs r
  have ne : κ ≠ η := fun eq => KP.mem_irrefl_d K η (eq ▸ hs.2.1)
  obtain_dep ⟨U, generic, _⟩ := internal_generic_l O e he hs.2.1 ne
  let E := extension_l M Z η R η U
  obtain_dep ⟨j, _, _, _, CE, wE, kE, aE, _, ma⟩ := ext generic
  exact_pack ⟨E, CE, j ω, j κ, j η, wE, kE, aE, ma⟩

/-- Only the external enumeration is restricted. The internal natural numbers
and cardinals are taken from L and then transported by the forcing theorem. -/
theorem ma_from_countable {M : Structure.{u}} (Z : M.Models ZF)
    (e : Nat → M.Domain) (he : Function.Surjective e) :
    ∃ (N : Structure.{u}) (CN : N.Models ZFC), HasMA N CN := by
  classical
  let K := ZF.models_kpi_l Z
  let W := l_model_l K
  let enum (n : Nat) : W.Domain :=
    if h : ∃ x : W.Domain, e n = x.val then h.choose else Classical.choice W.nonempty
  have onto : Function.Surjective enum := by
    intro x
    obtain ⟨n, hn⟩ := he x.val
    have h : ∃ y : W.Domain, e n = y.val := ⟨x, hn⟩
    refine ⟨n, ?_⟩
    unfold enum
    rw [dite_eq_left h]
    exact Subtype.ext (h.choose_spec.symm.trans hn)
  exact ma_extension (l_model_zfc_l Z) (js_gch_l (l_model_zf_l Z) (l_model_vl_l K)) enum onto

theorem ma_model : ∃ (N : Structure.{1}) (CN : N.Models ZFC), HasMA N CN := by
  obtain_dep ⟨M, C, _, e, he⟩ := countable_ground_l
  exact ma_from_countable (ZFC.models_zf_l C) e he

end InfinitaryCombinatorics.Suslin

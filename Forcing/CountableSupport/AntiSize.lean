import StemBounds
import HechlerContinuum

/-! A finite side of slaloms rather than a finite side of functions.
The ambient pool is the internal function space from ω to its power set. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


open Stem
theoremₛ AntiLocalization.realSized : RealSized.{u} AntiLocalization.formula := by
  intro N z η sat w P k hw power inf cap
  obtain_dep ⟨a,ha,pos⟩ := (Stem.formula_iff z antiStemTest avoidTest η).mp sat
  have eq := Structure.IsOmega.eq_l z.1 ha hw
  subst a
  have h := ZFC.models_zf_l z
  have refl : N.CardinalLessOrEqual (pairing z) w w := ZF.exists_inclusionInjection h _ (fun _ hx => hx)
  obtain_dep ⟨S,space,count⟩ := ZF.fseq_countable_space_l (pairing z) h hw refl
  obtain_dep ⟨X,fns⟩ := ZF.exists_functionSpace h (pairing z) w P
  have size := ZF.power_function_bound_l (pairing z) h hw
    ⟨ZF.omega_cardinal_l (pairing z) h hw,refl⟩ refl power fns
  apply Stem.family_bound z hw size inf cap pos count
  intro s F ok
  obtain ⟨seq,fin,all⟩ := (anti_read z w s F).mp ok
  exact ⟨(space s).mpr seq,fin,fun f hf => (fns f).mpr (slalom_fn z power (all f hf))⟩

end InfinitaryCombinatorics.CountableSupport

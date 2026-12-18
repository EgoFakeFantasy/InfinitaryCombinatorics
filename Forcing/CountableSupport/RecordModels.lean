import RecordIteration
import ChainResult
import Density

/-! The groupwise density number in countable support Miller and Laver iterations over CH. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace GroupwiseTrees
open YesMetaZFC.SetTheory.Descriptive YesMetaZFC.SetTheory.Combinatorics
open Characteristics.Groupwise
variable {w A T B R S p q r x y t s v u n a b i k m f g H D E J X Y L j z P F Q C W κ γ δ α : M.Domain}

variable (I : kpair_convention_l.Interpretation M) in
set_predicate GTwo_d / gTwo_m () bound in M using I :=
  ⟪∃ w k c P, Values.baseValues_sat_l(w,k,c,P) ∧ diagonal_sat_l(w,k) ∧ gAt_sat_l(w,c)⟫

noncomputable def gTwo : Sentence := ⟨gTwo_m,gTwo_m_freeClosed⟩

/-- A proper separative iterand of size at most the continuum
admitting the splitting-node pruning gives the high value of 𝔤.
The terminal cardinal arithmetic is derived in the extension. -/
theoremₛ high_g {θ : UnarySchema 2} (spec : Definable.IsProper.{u} θ)
    (small : RealSized.{u} θ) (sep : SepFactor.{u} θ) (kind : TreeSchema.{u} θ) :
    Definable.Result.{u} θ gTwo true := by
  intro G z _ _ w k c P δ b F K D V ground it hd hv U₀ gen η
  obtain ⟨hw,one,two,power,ch⟩ := ground
  obtain ⟨wk,kc,inf,_,regG⟩ := successor_facts z hw one two
  obtain ⟨rule,pr⟩ := rules z hw (Definable.factor z θ spec (Definable.nilEnv w))
  have den := prefix_density z hw one two power ch spec small sep it
  have row := it.1.stages c D V hd hv
  have ez := preserves_zfc_l row.order z gen
  obtain_dep ⟨p,gp⟩ := gen.inhabited
  have gb := gen.upward p b gp row.base (row.top p (gen.proper p gp).1)
  obtain_dep ⟨e,chk,full,inj⟩ := check_map_l row.order (ZFC.models_zf_l z) gen gb
  have nat := image_omega_l (hEN := ez.1) e inj full (ZFC.models_zf_l z)
    (internal_foundation_l row.order (ZFC.models_zf_l z) gen) hw
    (fun Y => KP.difference_exists_d (ZF.modelsKP (ZFC.models_zf_l ez)) Y (e w))
  obtain_dep ⟨first,second,reg,Q,py,upper⟩ :=
    two_model z hw one two power ch rule pr it den hd hv gen ez e chk full inj nat
  obtain ⟨lt,below,_,regK,_⟩ := successor_facts ez nat first second
  have cap : PrefixBound z ez c F K (e k) := prefix_bound_of_density z hw rule pr it
    power ch inf den ez e chk (ZF.exists_inclusionInjection (ZFC.models_zf_l ez)
      (pairing ez) (fun _ h => h))
  have lim := bounded_limit_of_large z regG (regG.1.1.transitive k kc w wk)
  have all := diagonal_at z spec kind hw it lim hd hv gen ez e chk full inj nat lt reg regK below cap
  obtain ⟨cont,num⟩ := exact_value ez nat py second upper all
  exact (gTwo_sat_l (pairing ez) ez.1 η).mpr
    ⟨e w,e k,e c,Q,⟨nat,first,second,py,cont⟩,all,num⟩

theoremₛ miller_high : Definable.Result.{u} Miller.formula gTwo true :=
  high_g Miller.presentation.projections Miller.realSized Miller.sepFactor miller

theoremₛ laver_high : Definable.Result.{u} Laver.formula gTwo true :=
  high_g Laver.presentation.projections Laver.realSized Laver.sepFactor laver

theoremₛ derives_miller :
    Derives ZFC (Definable.properResult Miller.formula gTwo) :=
  Definable.derives_proper_result _ _ Miller.presentation.projections miller_high

theoremₛ derives_laver :
    Derives ZFC (Definable.properResult Laver.formula gTwo) :=
  Definable.derives_proper_result _ _ Laver.presentation.projections laver_high

end GroupwiseTrees
end InfinitaryCombinatorics.CountableSupport

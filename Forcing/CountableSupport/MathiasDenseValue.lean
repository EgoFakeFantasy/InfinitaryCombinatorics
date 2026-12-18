import MathiasDistributivity
import ChainResult
import LongIterations

/-! The distributivity number is ℵ₂ in the full countable support Mathias model. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace Mathias
variable {ω top w z₀ o e N θ U Q O I z d l h g c κ A L B S D V T X Y R E J F K H G i j k m n a b s x y p q r u v f t P W γ δ α : M.Domain}

open Characteristics Characteristics.Cone

variable (I : kpair_convention_l.Interpretation M) in
set_predicate HTwo_d / hTwo_m () bound in M using I :=
  ⟪∃ w k c P, Values.baseValues_sat_l(w,k,c,P) ∧ Cone.diagonal_sat_l(w,k) ∧ hAt_sat_l(w,c)⟫

noncomputable def hTwo : Sentence := ⟨hTwo_m,hTwo_m_freeClosed⟩

/-- At ω₂ over CH the ground density calculation supplies the size
bound on every earlier power set. The reflected family and the
condition below which density is demanded may be new. -/
theoremₛ high_h : Definable.Result.{u} formula hTwo true := by
  intro G z _ _ w k c P δ b F K D V ground it hd hv U₀ gen η
  obtain ⟨hw,one,two,power,ch⟩ := ground
  obtain_dep ⟨ez,e,chk,full,inj,nat,first,second,reg,_,split,_,Q,py,cont⟩ :=
    omega_two z hw one two power ch it hd hv gen
  obtain ⟨wk,kc,inf,_,regG⟩ := successor_facts z hw one two
  obtain ⟨lt,below,_,regK,_⟩ := successor_facts ez nat first second
  obtain ⟨rule,pr⟩ := rules z hw
    (Definable.factor z formula presentation.projections (Definable.nilEnv w))
  have den := prefix_density z hw one two power ch presentation.projections realSized sepFactor it
  have cap : PrefixBound z ez c F K (e k) := prefix_bound_of_density z hw rule pr it
    power ch inf den ez e chk (ZF.exists_inclusionInjection (ZFC.models_zf_l ez)
      (pairing ez) (fun _ h => h))
  have lim := bounded_limit_of_large z regG (regG.1.1.transitive k kc w wk)
  have all := diagonal_at z hw it lim hd hv gen ez e chk full inj nat lt reg regK below cap
  have num := h_of_diagonal ez nat py second reg
    ((Values.read_least (pairing ez) (e w) (e c)).2.2.mpr split) all
  exact (hTwo_sat_l (pairing ez) ez.1 η).mpr
    ⟨e w,e k,e c,Q,⟨nat,first,second,py,cont⟩,all,num⟩

theoremₛ derives_distributivity :
    Derives ZFC (Definable.properResult formula hTwo) :=
  Definable.derives_proper_result _ _ presentation.projections high_h

end Mathias

end InfinitaryCombinatorics.CountableSupport

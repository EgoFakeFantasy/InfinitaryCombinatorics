import SilverLower
import StemValues
import CheckedIteration
import UniformStart
import BinaryValues

/-! The Silver model satisfies 𝔯 = 𝔠 = ℵ₂. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace Silver
open BinaryTree YesMetaZFC.SetTheory.Descriptive
variable {w A T B S p q r x y t s v u n a b i k m f g H D E J X Y L j z P F Q C W κ γ δ α : M.Domain}
local_alias "poset" => BinaryTree.Order pairs w B S A T true

variable (I : kpair_convention_l.Interpretation M) in
set_predicate ReapTwo_d / reapTwo_m () bound in M using I :=
  ⟪∃ w k c P, Values.baseValues_sat_l(w,k,c,P) ∧ Values.reapLeast_sat_l(w,c)⟫

noncomputable def reapTwo : Sentence := ⟨reapTwo_m,reapTwo_m_freeClosed⟩

/-- Apply the general lower bound at ω₂ over CH. Reuse the
cardinal and continuum computation of the binary tree iteration. -/
theoremₛ reaping : Definable.Result.{u} formula reapTwo true := by
  intro G z _ _ w k c P δ b F K D V ground it hd hv U₀ gen η
  obtain_dep ⟨ez,e,chk,full,inj,Q,base,_⟩ :=
    exact_values z test Silver.full presents derives_bounding_iteration ground it hd hv gen
  obtain ⟨hw,one,two,_,_⟩ := ground
  obtain ⟨wk,kc,_,_,reg⟩ := successor_facts z hw one two
  have ⟨nat,first,second,power,cont⟩ := base
  obtain ⟨_,_,_,_,cof⟩ := successor_facts ez nat first second
  obtain_dep ⟨f,hf⟩ := cont.2.symm (ZFC.models_zf_l ez) (pairing ez)
  have low := lower z hw it reg (two.1.transitive k kc w wk) hd hv gen ez e chk full inj nat cof
  exact (reapTwo_sat_l (pairing ez) ez.1 η).mpr
    ⟨e w,e k,e c,Q,base,Stem.reap_ceiling ez nat power cont.1 ⟨f,hf.1⟩ low⟩

theoremₛ derives_reaping : Derives ZFC (Definable.properResult formula reapTwo) :=
  Definable.derives_proper_result _ _ Silver.presentation.projections reaping

end Silver
end InfinitaryCombinatorics.CountableSupport

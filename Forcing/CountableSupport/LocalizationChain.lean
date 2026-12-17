import LocalizationMerge
import FiniteChain

/-! Finite slaloms over the model's ω are countable there. The
common extension theorem thus yields ccc, including for nonstandard
finite stems. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)

namespace Stem
variable {ω n F G H : M.Domain}

theoremₛ loc_stems (hw : M.IsOmega ω) :
    ∃ S, M.CardinalLessOrEqual pairs S ω ∧
      ∀ s F, Admits (M := M) locStemTest ω s F → M.mem s S := by
  obtainₛ id, hid := ⟪idₛ(ω)⟫ using pairs
  have refl : M.CardinalLessOrEqual pairs ω ω := ⟨id,hid.1⟩
  obtain_dep ⟨B,read,cb⟩ := ZF.finite_family_space_l pairs zf hw
    ⟨ZF.omega_cardinal_l pairs zf hw,refl⟩ refl
  obtain_dep ⟨S,space,count⟩ := ZF.fseq_countable_space_l pairs zf hw cb
  refine ⟨S,count,?_⟩
  intro s F admissible
  obtain_dep ⟨⟨n,hn,⟨Y,py,fn,width⟩,_⟩,_⟩ := (loc_read Z ω s F).mp admissible
  refine (space s).mpr ⟨n,hn,fn.1,fn.2.1,?_⟩
  intro i hi
  obtain_dep ⟨a,ha,e⟩ := fn.2.2 i hi
  have iw := (hw.isOrdinal kp).transitive.memberSubset hn i hi
  exact ⟨a,(read a).mpr ⟨(py a).mp ha,i,iw,width i a e⟩,e⟩

theoremₛ loc_ccc {A T b} (hw : M.IsOmega ω)
    (pos : Order_d locStemTest catchTest pairs ω A T b) : Ccc_d M pairs ω A T A := by
  obtain_dep ⟨S,count,bound⟩ := loc_stems Z hw
  exact labelled_ccc Z pos count bound (fun hp hq ps qs => loc_merge Z hw pos hp hq ps qs)

end Stem

theoremₛ Localization.chain : Definable.IsCCC.{u} Localization.formula := by
  refine ⟨Localization.ordered,?_⟩
  intro N nz η h
  obtain ⟨x,hx⟩ := (Formula.satisfies_exists_iff η Localization.formula.code.erase).mp h
  obtain_dep ⟨ω,hw,pos⟩ := (Stem.formula_iff nz Stem.locStemTest Stem.catchTest (η.push x)).mp hx
  exact ⟨ω,hw,Stem.loc_ccc nz hw pos⟩

end InfinitaryCombinatorics.CountableSupport

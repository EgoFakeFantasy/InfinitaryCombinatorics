import InfinitaryCombinatorics.Forcing.Boolean.ConcreteStems
import StemDifference

/-! Read the two eventual difference minima in the original language.
Each upper witness is a set of internal functions of size at most 𝔠. -/
noncomputable section
namespace InfinitaryCombinatorics.Forcing.Boolean
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport
open InfinitaryCombinatorics.CountableSupport.Values

namespace Iteration

variable {M : Structure.{1}} (Z : M.Models ZFC) {w k c P F : M.Domain} (hw : M.IsOmega w)
local_alias "pairs" => pairing Z
local_alias "zf" => ZFC.models_zf_l Z
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)
include Z hw

/-- The common sentence uses a non-strict lower endpoint for infinitely
many hits. The internal stem argument uses a strict one. -/
theoremₛ different_iff (f g : M.Domain) :
    Different_d pairs w f g ↔ ¬ Stem.Matches_d M w f g :=
  not_congr (cofinal_iff Z hw (fun n => ∃ a, M.mem a w ∧ Entry_d M n a f ∧ Entry_d M n a g))

theoremₛ match_self {f} (fn : M.IsSetFunctionFromTo pairs f w w) :
    Stem.Matches_d M w f f := by
  intro m hm
  obtain_dep ⟨i,si,hi⟩ := hw.1.2 m hm
  obtain_dep ⟨x,hx,ix⟩ := fn.2.2 i hi
  exact ⟨i,hi,si.predecessor_mem,x,hx,ix,ix⟩

theoremₛ choose_different {f} (fn : M.IsSetFunctionFromTo pairs f w w) :
    ∃ g, M.IsSetFunctionFromTo pairs g w w ∧ Different_d pairs w f g := by
  obtain_dep ⟨h,fh,above⟩ := later_point Z (Stem.infinite_omega hw)
  obtain_dep ⟨g,fg,comp⟩ := ZF.exists_compositionFunction zf pairs fn fh
  refine ⟨g,fg,(different_iff Z hw f g).mpr (fun hits => ?_)⟩
  obtain_dep ⟨o,_,ho⟩ := hw.1.1
  obtain_dep ⟨i,_,_,x,_,ix,ig⟩ := hits o ho
  obtain_dep ⟨_,a,ia,ax⟩ := (comp i x).mp ig
  have e := fn.1.2 i a x ia ix
  exact KP.mem_irrefl_d kp x (e ▸ (above a x ax).1)

theoremₛ baire_size {X} (py : M.IsPowerSetOf P w) (pow : M.IsCardinalOf pairs c P)
    (space : M.IsFunctionSpace pairs X w w) : M.CardinalLessOrEqual pairs X c := by
  obtain_dep ⟨i,hi⟩ := function_space_bound Z hw py space
  obtain_dep ⟨j,hj⟩ := pow.2.symm zf pairs
  exact ZF.exists_compositionInjection zf pairs hi hj.1

theoremₛ difference_at (py : M.IsPowerSetOf P w) (pow : M.IsCardinalOf pairs c P)
    (both : Stem.TwoWays_d pairs w c) : DiffBound_d pairs w c ∧ DiffDom_d pairs w c := by
  obtain_dep ⟨X,space⟩ := ZF.exists_functionSpace zf pairs w w
  have cap := baire_size Z hw py pow space
  constructor
  · refine ⟨pow.1,⟨X,cap,fun x => (space x).mp,?_⟩,?_⟩
    · intro f fn
      exact ⟨f,(space f).mpr fn,fun h => (different_iff Z hw _ _).mp h (match_self Z hw fn)⟩
    intro μ lt A small family
    obtain_dep ⟨d,fd,avoid⟩ := (both μ lt A small family).1
    refine ⟨d,fd,fun x hx no => no ((different_iff Z hw x d).mpr (fun hits => ?_))⟩
    obtain_dep ⟨m,hm,tail⟩ := avoid x hx
    obtain_dep ⟨i,hi,mi,a,_,ix,iy⟩ := hits m hm
    exact tail i hi mi a a ix iy rfl
  refine ⟨pow.1,⟨X,cap,fun x => (space x).mp,?_⟩,?_⟩
  · intro f fn
    obtain_dep ⟨g,fg,no⟩ := choose_different Z hw fn
    exact ⟨g,(space g).mpr fg,no⟩
  intro μ lt A small family
  obtain_dep ⟨g,fg,hits⟩ := (both μ lt A small family).2
  exact ⟨g,fg,fun x hx no => (different_iff Z hw g x).mp no (hits x hx)⟩

end Iteration

end InfinitaryCombinatorics.Forcing.Boolean

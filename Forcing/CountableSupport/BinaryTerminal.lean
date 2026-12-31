import BinaryValues
import CheckedIteration
import UniformStart

/-! Reading the three small minima and the large continuum in a single extension. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)

variable {ω δ F K γ D V b α B R : M.Domain} {U : M.Domain → Prop}
local_alias "later" => extension_l M zf D V D U

namespace BinaryTree

variable (I : kpair_convention_l.Interpretation M) in
set_predicate Terminal_d / terminal_m () bound in M using I :=
  ⟪∃ w k c P, Values.baseValues_sat_l(w,k,c,P) ∧ Values.unbLeast_sat_l(w,k) ∧
    Values.domLeast_sat_l(w,k) ∧ Values.splitLeast_sat_l(w,k)⟫

noncomputable def terminal : Sentence := ⟨terminal_m,terminal_m_freeClosed⟩

variable (L : BinarySchema 1)

theoremₛ terminal_generic (top : TreeFactor.Full.{u} L) (spec : Presents.{u} L)
    (keep : Derives ZFC (Bounding.forced (TreeFactor.formula L)))
    {κ P} (ground : GroundCH_d pairs ω κ γ P)
    (it : Row_iteration_d pairs true ω b (successor (Definable.nameSchema (TreeFactor.formula L)))
      (Definable.nilEnv ω) δ F K)
    (hd : Entry_d M γ D F) (hv : Entry_d M γ V K) (gen : Generic_d M D V D U)
    (η : Env (later) 0) : Formula.satisfies η terminal_m := by
  obtain_dep ⟨ez,e,_,_,_,Q,base,ub,dom,sp⟩ := exact_values Z L top spec keep ground it hd hv gen
  exact (terminal_sat_l (pairing ez) ez.1 η).mpr ⟨e ω,e κ,e γ,Q,base,ub,dom,sp⟩

/-- Use the actual ground, history and generic of the named forcing. -/
theoremₛ model (top : TreeFactor.Full.{1} L) (spec : Presents.{1} L)
    (keep : Derives ZFC (Bounding.forced (TreeFactor.formula L)))
    (extension : Definable.HasLongModel (TreeFactor.formula L) true) :
    ∃ N : Structure.{1}, N.Models (Values.withSentence terminal) := by
  obtain_dep ⟨G,z,_,_,ω,κ,γ,P,_,_,_,_,D,V,U,ground,_,it,hd,hv,_,gen,ez⟩ := extension
  let N := extension_l G (ZFC.models_zf_l z) D V D U
  refine ⟨N,ez.1,fun s hs => ?_⟩
  rcases hs with h | rfl
  · exact ez.2 s h
  rw [Structure.satisfiesSentence_iff]
  exact fun f => terminal_generic z L top spec keep ground it hd hv gen ⟨Fin.elim0,f⟩

end BinaryTree

end InfinitaryCombinatorics.CountableSupport

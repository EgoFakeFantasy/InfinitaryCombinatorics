import JointResults
import CategoryLimit
import CategoryMinima
import StemDifference

/-! Both category minima are exactly the continuum in the two stem models. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)

variable {ω δ F K γ D V b α B : M.Domain} {U : M.Domain → Prop}
local_alias "later" => extension_l M zf D V D U

namespace BaireCategory
open Stem
variable {κ P cf : M.Domain} {C R : BinarySchema 1}
local_alias "iter" => Row_iteration_d pairs false ω b (successor (Definable.nameSchema (formula C R)))
  (Definable.nilEnv ω) δ F K


variable (I : kpair_convention_l.Interpretation M) in
set_predicate CategoryTwo_d / categoryTwo_m () bound in M using I :=
  ⟪∃ w k c P S N, Values.baseValues_sat_l(w,k,c,P) ∧ space_sat_l(w,S,N) ∧
    cov_sat_l(w,S,N,c) ∧ non_sat_l(w,S,N,c)⟫

noncomputable def categoryTwo : Sentence := ⟨categoryTwo_m,categoryTwo_m_freeClosed⟩

theoremₛ category_model (spec : Definable.IsCCC.{u} (formula C R))
    (high : HighFactor.{u} C R) (sized : RealSized.{u} (formula C R))
    (old : Definable.Result.{u} (formula C R) difference false) :
    Definable.Result.{u} (formula C R) categoryTwo false := by
  intro G z enum onto w k c P δ b F K D V ch it hd hv U gen η
  obtain ⟨wk,kc,_,_,reg⟩ := successor_facts z ch.1 ch.2.1 ch.2.2.1
  have wc := ch.2.2.1.1.transitive k kc w wk
  obtain_dep ⟨ez,e,Q,chk,full,inj,regular,base,_⟩ :=
    final_values z spec high sized enum onto ch it hd hv gen
  obtain_dep ⟨v,j,d,Y,prev,_,_,two⟩ := (difference_sat_l (pairing ez) ez.1 η).mp
    (old G z enum onto ch it hd hv gen η)
  obtain ⟨rfl,_,rfl,_⟩ := Definable.align_base ez base prev
  obtain_dep ⟨S,N,space⟩ := universe_exists ez base.1
  have size := size_bound ez base.1 base.2.2.2.1 base.2.2.2.2 space
  refine (categoryTwo_sat_l (pairing ez) ez.1 η).mpr ⟨e w,e k,e c,Q,S,N,base,space,
    ⟨regular.1,singletons ez base.1 space regular.1.1 size,?_⟩,
    non_of_avoid ez base.1 space regular.1 size (fun i hi X small fns => (two i hi X small fns).1)⟩
  intro i hi A small cover
  obtain_dep ⟨g,fg,miss⟩ := no_cover z spec high ch.1 it reg wc hd hv gen ez e chk full inj
    base.1 regular S space.1 i A hi small (fun X hx => (cover.1 X hx).2)
  obtain_dep ⟨X,hx,gx⟩ := cover.2 g ((space.2 g).mpr fg)
  exact miss X hx gx

theoremₛ ed_category : Definable.Result.{u} EventuallyDifferent.formula categoryTwo false :=
  category_model EventuallyDifferent.chain diff_factor EventuallyDifferent.realSized ed_difference

theoremₛ anti_category : Definable.Result.{u} AntiLocalization.formula categoryTwo false :=
  category_model AntiLocalization.chain anti_factor AntiLocalization.realSized anti_difference

end BaireCategory

end InfinitaryCombinatorics.CountableSupport

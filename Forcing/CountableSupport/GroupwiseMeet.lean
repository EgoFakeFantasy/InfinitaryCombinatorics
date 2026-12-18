import GroupwisePull
import GroupwiseCofinality

/-! Closure of the collection of groupwise dense families under intersections of size below 𝔤. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace Characteristics.Groupwise
open YesMetaZFC.SetTheory.Combinatorics

variable {w k P B X Y f g i j n m a b z s t D F H A L E R Q U V N d γ α β T v x y u c e r h l μ δ C : M.Domain}

section
variable (I : kpair_convention_l.Interpretation M)

private set_predicate Inverse_d / inverse_m (w f D E) in M using I :=
  ⟪∀ L, L ∈ E ↔ pull_sat_l(w,f,D,L)⟫

set_predicate Meet_d / meet_m (w F Y) in M using I :=
  ⟪sp_inf_sat_l(w,Y) ∧ ∀ D ∈ F, Y ∈ D⟫

end

/-- Every small collection has a common member containing
infinitely many blocks of any specified partition. -/
theoremₛ simultaneous (hw : M.IsOmega w) (power : M.IsPowerSetOf P w)
    (ga : GAt_d pairs w g) (lt : M.mem α g) (cap : M.CardinalLessOrEqual pairs F α)
    (dense : ∀ D, M.mem D F → Dense_d pairs w D) (inf : Sp_inf_d pairs w X) :
    ∃ Y, Meet_d pairs w F Y ∧ ContainsBlocks_d M w X Y := by
  obtain_dep ⟨f,seq⟩ := Cone.listing Z hw inf
  let ρ := ((Definable.nilEnv w).push w).push f
  let φ : BinarySchema 2 := {
    code := closedₛ inverse_m (.bound 3) (.bound 2) (.bound 1) .newest }
  have rel D E : φ.denote ρ D E ↔ Inverse_d pairs w f D E :=
    readₛ inverse_sat_l pairs Z.1 ((ρ.push D).push E)
      (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨_,A,af,law⟩ := ZFC.collect_choice_l pairs Z φ ρ F (by
    intro D _
    obtainₛ E,mem := ⟪L ∈ P | pull_sat_l(w,f,D,L)⟫ using pairs
    exact ⟨E,(rel D E).mpr fun L => (mem L).trans
      ⟨And.right,fun h => ⟨(power L).mpr h.1.1,h⟩⟩⟩)
  obtainₛ H,ran := ⟪ranₛ(A)⟫
  have small := small_range Z (ga.1.1.mem lt) cap af.1 af.2.1 ran
  have common : ∃ L, Meet_d pairs w H L := by
    apply Classical.byContradiction
    intro no
    refine ga.2.2 α lt H small ⟨fun E he => ?_,no⟩
    obtain_dep ⟨D,de⟩ := (ran E).mp he
    exact pull_dense Z hw seq (dense D (af.input_mem_of_pairMember de))
      ((rel D E).mp (law D E de))
  obtain_dep ⟨L,li,all⟩ := common
  obtain_dep ⟨Y,uy,yi,hit⟩ := block_union Z hw seq ((Cone.infinite Z hw).mp li)
  refine ⟨Y,⟨yi,fun D hd => ?_⟩,hit⟩
  obtain_dep ⟨E,_,de⟩ := af.2.2 D hd
  obtain_dep ⟨_,V,hv,uv⟩ := ((rel D E).mp (law D E de) L).mp
    (all E ((ran E).mpr ⟨D,de⟩))
  have eq := Z.1.eq_of_same_members V Y fun t => (uv t).trans (uy t).symm
  exact eq ▸ hv

theoremₛ intersection (hw : M.IsOmega w) (power : M.IsPowerSetOf P w)
    (ga : GAt_d pairs w g) (lt : M.mem α g) (cap : M.CardinalLessOrEqual pairs F α)
    (dense : ∀ D, M.mem D F → Dense_d pairs w D)
    (mem : ∀ Y, M.mem Y E ↔ Meet_d pairs w F Y) : Dense_d pairs w E := by
  refine ⟨fun Y hy => ((mem Y).mp hy).1,?_,?_⟩
  · intro Y hy V big below
    exact (mem V).mpr ⟨big,fun D hd =>
      (dense D hd).2.1 Y (((mem Y).mp hy).2 D hd) V big below⟩
  intro X inf
  obtain_dep ⟨Y,good,hit⟩ := simultaneous Z hw power ga lt cap dense inf
  exact ⟨Y,(mem Y).mpr good,hit⟩

end Characteristics.Groupwise
end InfinitaryCombinatorics.CountableSupport

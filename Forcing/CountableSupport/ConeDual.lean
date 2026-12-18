import ConeMaps

/-! Escape witnesses, dual cones and contravariance. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace Cones
open YesMetaZFC.SetTheory.Internal InternalRelation
variable {w A B C D E F G H I J K L P Q R S T U V W X Y Z' t r s u v p q x y z a b c d e f g h k l m n i j α β γ δ ν N χ o ω μ θ κ ξ₀ ψ ρ σ τ η ι ε ξ ζ : M.Domain}
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "ent" => Entry_d M
local_alias "func" => M.IsSetFunctionFromTo pairs
local_alias "ord" => M.IsOrdinal
include Z in
theoremₛ opposite (X Y R : M.Domain) : ∃ T, Opposite_d M X Y R T := by
  obtainₛ W,mem := ⟪X ∪ Y⟫
  obtainₛ T,_rel,read := ⟪y, x ∈ W | ¬ entry_sat_l(x,y,R)⟫ using pairs
  refine ⟨T,fun x hx y hy => (read y x).trans ?_⟩
  exact ⟨fun h => h.2.2,fun h => ⟨(mem y).mpr (.inr hy),(mem x).mpr (.inl hx),h⟩⟩

theoremₛ escape_iff (opp : Opposite_d M X Y R T) :
    Escape_d pairs X Y R D E f ↔ Cone_d pairs Y X T D E f := by
  constructor
  · rintro ⟨fn,h⟩
    refine ⟨fn,fun y hy => ?_⟩
    obtain_dep ⟨a,ha,law⟩ := h y hy
    exact ⟨a,ha,fun i hi ai x hx ix => (opp x hx y hy).mpr (law i hi ai x hx ix)⟩
  rintro ⟨fn,h⟩
  refine ⟨fn,fun y hy => ?_⟩
  obtain_dep ⟨a,ha,law⟩ := h y hy
  exact ⟨a,ha,fun i hi ai x hx ix => (opp x hx y hy).mp (law i hi ai x hx ix)⟩

/-- A tail escape witness is exactly a cone for the dual.
Only values on the actual two domains are used. -/
theoremₛ escape_reduces :
    (∃ f, Escape_d pairs X Y R D E f) ↔
      (system M X Y R).dual.Reduces (system M D D E) pairs := by
  obtain_dep ⟨T,opp⟩ := opposite Z X Y R
  constructor
  · rintro ⟨f,hf⟩
    obtain_dep ⟨g,F,left,right,law⟩ := (cob_reduces Z).mp ⟨f,(escape_iff Z opp).mp hf⟩
    refine ⟨g,F,left,right,fun y a i x hy hi ya ix ai => ?_⟩
    obtain_dep ⟨z,hz,iz⟩ := right.2 i hi
    obtain_dep ⟨_,_,fn⟩ := right.1
    exact (opp x (fn.1.2 i z x iz ix ▸ hz) y hy).mp (law y a i x hy hi ya ix ai)
  rintro ⟨g,F,left,right,law⟩
  have con : COB_d pairs Y X T D E := by
    refine (cob_reduces Z).mpr ⟨g,F,left,right,fun y a i x hy hi ya ix ai => ?_⟩
    obtain_dep ⟨z,hz,iz⟩ := right.2 i hi
    obtain_dep ⟨_,_,fn⟩ := right.1
    exact (opp x (fn.1.2 i z x iz ix ▸ hz) y hy).mpr (law y a i x hy hi ya ix ai)
  obtain_dep ⟨f,hf⟩ := con
  exact ⟨f,(escape_iff Z opp).mpr hf⟩

theoremₛ tukey_dual (o : Opposite_d M X Y R U) (p : Opposite_d M P Q T V)
    (h : Tukey_d pairs X Y R P Q T) : Tukey_d pairs Q P V Y X U := by
  obtain_dep ⟨g,f,fg,ff,law⟩ := h
  refine ⟨f,g,ff,fg,fun i hi x hx y a iy xa yx => ?_⟩
  exact (p a (fg.output_mem_of_pairMember xa) i hi).mpr
    fun ai => (o x hx y (ff.output_mem_of_pairMember iy)).mp yx (law x hx i hi a y xa iy ai)

end Cones
end InfinitaryCombinatorics.CountableSupport

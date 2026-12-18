import ConeDual

/-! Passing to cofinal subsets of the index preorder. -/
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
/-- The inclusion of a cofinal subset and a selection of upper
bounds give the two Tukey connections, without a monotone choice. -/
theoremₛ cofinal_maps (pre : Preord_d M D E) (cof : Cofinal_d M D E A) :
    COB_d pairs D D E A E ∧ COB_d pairs A A E D E := by
  obtainₛ f,ff,eq := ⟪i ∈ A ↦ j ∈ D | j = i⟫ using pairs
  case bound => exact fun i _ hi e => e.symm ▸ cof.1 i hi
  let ρ := (Definable.nilEnv D).push E
  let φ : BinarySchema 1 := { code := closedₛ entry_m (.bound 1) .newest (.bound 2) }
  have rel i j : φ.denote ρ i j ↔ ent i j E :=
    readₛ entry_sat_l M Z.1 ((ρ.push i).push j) (.bound 1) .newest (.bound 2)
  obtain_dep ⟨g,hg,pick⟩ := ZFC.uniformize_formula_l pairs Z φ ρ (X := D) (Y := A) (by
    intro i hi
    obtain_dep ⟨j,hj,ij⟩ := cof.2 i hi
    exact ⟨j,hj,(rel i j).mpr ij⟩)
  constructor
  · refine ⟨f,ff,fun x hx => ?_⟩
    obtain_dep ⟨a,ha,xa⟩ := cof.2 x hx
    refine ⟨a,ha,fun i hi ai y _ iy => ?_⟩
    have e := ((eq i y).mp iy).2
    exact e.symm ▸ pre.2 x a i hx (cof.1 a ha) (cof.1 i hi) xa ai
  exact ⟨g,hg,fun x hx => ⟨x,cof.1 x hx,fun i hi xi y hy iy =>
    pre.2 x i y (cof.1 x hx) hi (cof.1 y hy) xi ((rel i y).mp (pick i y iy))⟩⟩

theoremₛ cofinal_cones (pre : Preord_d M D E) (cof : Cofinal_d M D E A) :
    COB_d pairs X Y R D E ↔ COB_d pairs X Y R A E := by
  obtain ⟨f,g⟩ := cofinal_maps Z pre cof
  rw [cob_iff Z,cob_iff Z]
  exact ⟨fun h => compose Z h ((cob_iff Z).mp f),fun h => compose Z h ((cob_iff Z).mp g)⟩

theoremₛ cofinal_escape (pre : Preord_d M D E) (cof : Cofinal_d M D E A) :
    (∃ f, Escape_d pairs X Y R D E f) ↔ (∃ g, Escape_d pairs X Y R A E g) := by
  obtain_dep ⟨T,o⟩ := opposite Z X Y R
  exact (exists_congr fun _ => escape_iff Z o).trans
    ((cofinal_cones Z pre cof).trans (exists_congr fun _ => (escape_iff Z o).symm))

end Cones
end InfinitaryCombinatorics.CountableSupport

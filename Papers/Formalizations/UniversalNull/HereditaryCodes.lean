import Formalizations.UniversalNull.SmallCode
import Formalizations.UniversalNull.SmallSubsets

noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport InfinitaryCombinatorics.CountableSupport.CantorMass
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "ent" => Entry_d M
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)
variable {w P Q f g h x y u v a b i j m n r s t X Y A B V T : M.Domain}
variable {R D k l p q c d A₀ N O C E F G H I J K L S U W z o : M.Domain}
variable {X₀ X₁ Y₀ Y₁ E₀ E₁ W₀ W₁ V₀ V₁ T₀ T₁ u₀ u₁ a₀ a₁ b₀ b₁ c₀ c₁ n₀ n₁ : M.Domain}
local_alias "pow" => M.IsPowerSetOf
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "prod" => M.IsCartesianProduct pairs
local_alias "fin" => Finite_d pairs w
local_alias "fn" => M.IsSetFunctionFromTo pairs
open YesMetaZFC.SetTheory.Internal
variable {μ ν ξ η α β γ δ ρ σ τ E₂ X₂ Y₂ K₀ K₁ K₂ A₁ A₂ : M.Domain}
variable {e e₀ e₁ d₀ d₁ t₀ t₁ s₀ s₁ p₀ p₁ q₀ q₁ r₀ r₁ : M.Domain}
variable (hw : M.IsOmega w) (py : pow P w)
open YesMetaZFC.SetTheory.InnerModel

/- Only the abstract diagram, before placing its support in the long ordinal,
has to be hereditarily small. Its entire isomorphism data may be one colour. -/
include hw in
theoremₛ hereditary_codes (ia : M.IsInfiniteCardinal pairs w a)
    (sk : Ground.Level_d pairs a k) (layer : H_d pairs k H) : card H k := by
  have ak := inc Z (sk.1.1.1.transitive.memberSubset sk.1.2.1)
  have ik : M.IsInfiniteCardinal pairs w k := ⟨sk.1.1,CantorMass.trans Z ia.2 ak⟩
  obtainₛ Q,sq := ⟪a × a⟫ using pairs
  obtainₛ P,pp := ⟪𝒫(Q)⟫
  obtainₛ A,pa := ⟪a × P⟫ using pairs
  have small := ZF.infinite_product_l pairs zf hw ia (CantorMass.refl Z a) (CantorMass.refl Z a) sq
  have subsets := small_subsets Z hw ik sk (CantorMass.refl Z a) (CantorMass.trans Z small ak)
    (A := P) (fun X hx => ⟨(pp _).mp hx,CantorMass.trans Z (inc Z ((pp _).mp hx)) small⟩)
  let ρ := (Definable.nilEnv a).push a
  let φ : BinarySchema 1 := {code := closedₛ[pointCode_m_freeClosed] pointCode_m}
  have read x p : φ.denote ρ x p ↔ PointCode_d M p x a :=
    readₛ pointCode_sat_l M Z.1 ((ρ.push x).push p)
  obtain_dep ⟨f,ff,law⟩ := ZFC.uniformize_formula_l pairs Z φ ρ (X := H) (Y := A) (by
    intro x hx
    obtain_dep ⟨p,hp,code⟩ := point_code Z ((layer _).mp hx) sk.1 sq pp pa
    exact ⟨p,hp,(read _ _).mpr code⟩)
  exact CantorMass.trans Z ⟨f,ff,fun _ _ _ xp yp =>
    point_code_unique Z ((read _ _).mp (law _ _ xp)) ((read _ _).mp (law _ _ yp))⟩
    (ZF.infinite_product_l pairs zf hw ik ak subsets pa)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation

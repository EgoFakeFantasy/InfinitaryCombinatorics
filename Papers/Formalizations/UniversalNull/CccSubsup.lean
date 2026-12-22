import Formalizations.UniversalNull.SmallCompletion
import Formalizations.UniversalNull.ChargeSupremum

/-! In a ccc complete Boolean algebra every supremum is witnessed by an internally countable subfamily. -/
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
open Forest Insertion Samples BooleanZF Compression Support
open RandomInput
variable (alg : Cba_d pairs B S z) (cc : Ccc_d M pairs w B S z)
    (ia : M.IsInfiniteCardinal pairs w a) (sa : Ground.Level_d pairs w a)
    (reg : M.IsRegularCardinal pairs a)

variable (M : Structure.{u}) in
set_predicate CoversPoint_d / coversPoint_m (i x S) bound in M :=
  ⟪entry_sat_l(x,i,S)⟫

include alg cc in
theoremₛ ccc_subsup (sub : M.MemberSubset I B) (sup : Bsup_d pairs B S I x) :
    ∃ J, M.MemberSubset J I ∧ card J w ∧ Bsup_d pairs B S J x := by
  obtainₛ D,cut := ⟪p ∈ B | ∃ i ∈ I, entry_sat_l(p,i,S)⟫
  have dense : Dense_d M B S z (fun p => M.mem p D) x := by
    intro q qx
    obtain_dep ⟨p,hp,nz,pq,i,hi,pi⟩ := sup_refinement Z alg sub sup qx.1 qx.2.1 qx.2.2
    exact ⟨p,⟨hp,nz,pq⟩,(cut _).mpr ⟨hp,i,hi,pi⟩⟩
  obtain_dep ⟨A,anti,hit,pred⟩ := antichain_dense_l Z (Forest.boolean_order Z alg) sup.1 dense
  let η := (Definable.nilEnv S).push S
  let φ : BinarySchema 1 := {code := closedₛ[coversPoint_m_freeClosed] coversPoint_m}
  have rd p i : φ.denote η p i ↔ ent p i S :=
    readₛ coversPoint_sat_l M Z.1 ((η.push p).push i)
  obtain_dep ⟨f,ff,read⟩ := ZFC.uniformize_formula_l pairs Z φ η (X := A) (Y := I) (by
    intro p hp
    obtain_dep ⟨i,hi,pi⟩ := ((cut _).mp (hit _ hp).1).2
    exact ⟨i,hi,(rd _ _).mpr pi⟩)
  obtainₛ J,ran := ⟪ranₛ(f)⟫
  have ji : M.MemberSubset J I := fun _ h =>
    ((ran _).mp h).elim fun _ pi => ff.output_mem_of_pairMember pi
  refine ⟨J,ji,CantorMass.trans Z (family_size Z ff ran) (cc _ anti),sup.1,
    fun _ h => sup.2.1 _ (ji _ h),?_⟩
  intro y hy upper
  refine cover_le Z alg sup.1 hy ?_ pred (fun _ h => (anti.1 _ h).1)
  intro p hp
  obtain_dep ⟨i,hi,pi⟩ := ff.2.2 _ hp
  exact alg.order.trans _ _ _ (anti.1 _ hp).1 (sub _ hi) hy ((rd _ _).mp (read _ _ pi))
    (upper _ ((ran _).mpr ⟨p,pi⟩))

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation

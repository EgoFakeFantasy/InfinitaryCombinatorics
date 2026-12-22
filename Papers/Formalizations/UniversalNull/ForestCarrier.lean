import Formalizations.UniversalNull.FaForest
import Formalizations.UniversalNull.ColumnCost
import Formalizations.UniversalNull.PositiveColumn

/-! Price the regular-open completion of the relative forest and retain its exact projection to the prefix. -/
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
open Forest Insertion BooleanZF Support
open Samples Samples.Pricing RandomInput
variable (ord : Cond_order_d M v L v) (hd : M.mem d v) (top : ∀ p, M.mem p v → ent p d L)
    (os : Cond_order_d M s R s) (hb : M.mem b s) (high : ∀ p, M.mem p s → ent p b R)
    (infima : CompatibleMeets M s R)
    (pr : Projection_d pairs s R v L G) (fa : Fa_d pairs w v L d s R G)
    (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (nt : Name_d M v T) (nh : Name_d M v t)
    (values : ForestValues Z w s G R b v L d A T t ord)
    (step : Two_step_d M v L v d A T U C K) (dst : Cond_order_d M C K C)
    (raw : Projection_d pairs C K v L f)
    (coord : ∀ x p, ent x p f ↔ M.mem x C ∧ ∃ r, KPair_d M x p r)
open Compression
variable {K₀' L₀' z₀ : M.Domain}
    (start : Cba_d pairs K₀' L₀' z₀) (base : PositiveCarrier_d pairs K₀' L₀' z₀ v L d)

include hw ord os hb high infima pr fa onto nt nh values step dst raw coord start base in
theoremₛ forest_carrier (hc : M.mem x C) (empty : ∀ a, ¬ M.mem a z) :
    ∃ Y O e J W h g i, OpenPart_d pairs C K Y O z e J W ∧ PositiveCarrier_d pairs Y O z e J C ∧
      Dmap_d C K C e J e W ∧ ColumnMap_d pairs K₀' L₀' z₀ Y O z f h ∧ Cbh_d pairs K₀' L₀' z₀ Y O z h ∧
      ProjectSection_d pairs e J v L g i ∧ (∀ p y, ent p y i ↔ M.mem p v ∧ ent p y h) ∧
      Composite_d M W g f ∧ Fa_d pairs w v L d e J g := by
  have paid := fa_forest Z hw ord base.2.2.1 base.2.2.2 os hb high infima pr fa enum onto
    nt nh values step dst raw coord
  obtain_dep ⟨Y,O,a,fam,emp,le,alg⟩ := ropen_completion_l zf dst
  have eq := Z.1.eq_of_same_members a z (fun x => iff_of_false (emp x) (empty x))
  subst a
  have ro : Regular_d M C K Y O z := ⟨fam,emp,le⟩
  obtainₛ e,members := ⟪x ∈ Y | ¬ x = z⟫
  obtainₛ J,gr,rule := ⟪x,y ∈ e | entry_sat_l(x,y,O)⟫ using pairs
  have part : PositivePart_d M Y O z e J := ⟨members,rule⟩
  obtain_dep ⟨W,st,dm⟩ := completion_points Z dst ro alg part
  obtain ⟨highC,great⟩ := open_part_top Z st hc
  obtain_dep ⟨h,g,i,col,hom,_,proj,sec,read⟩ := completed_column Z start base.1 st dst raw
  have co := principal_projection Z start raw col st proj sec read base
  exact ⟨Y,O,e,J,W,h,g,i,st,⟨part,gr.1,highC,great⟩,dm,col,hom,⟨proj,sec⟩,read,co,
    (fa_dense_upper Z ord dst raw base.2.2.1 base.2.2.2 (open_part_order Z st) proj dm
      st.2.2.2.1 co enum onto).mp paid⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation

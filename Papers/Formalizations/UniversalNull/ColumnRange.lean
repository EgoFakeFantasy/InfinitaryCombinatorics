import Formalizations.UniversalNull.PositiveColumn
import Formalizations.UniversalNull.CohenVertex

/-! The canonical column occupies the specified closed subalgebra, independently of the presentation of the lower completion. -/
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
variable (base : Cba_d pairs K L o) (part : PositivePart_d M K L o D V)
    (oc : Cond_order_d M C S C) (pr : Projection_d pairs C S D V f)
    (reg : Regular_d M C S A R z) (alg : Cba_d pairs A R z)
    (col : ColumnMap_d pairs K L o A R z f F)
    (completed : Completed_d pairs C D V f z A R X)
    (stage : OpenPart_d pairs C S A R z U T h)
    (pg : Projection_d pairs U T D V g) (sec : Section_d pairs U T D V g I)
    (read : ∀ x y, ent x y I ↔ M.mem x D ∧ ent x y F)

include base part pr reg col completed in
theoremₛ column_range : ∀ y, M.mem y X ↔ ∃ p, ent p y F := by
  obtain_dep ⟨B,W,j,src,_,emb⟩ := completed
  obtain_dep ⟨m,iso,rep,_⟩ := identify_part Z base part src
  have same p b y x (pb : ent p b m) (by' : ent b y j) (px : ent p x F) : x = y := by
    have hx := (reg.1 _).mp (col.1.1.output_mem_of_pairMember px)
    have hy := (reg.1 _).mp (emb.1.function.output_mem_of_pairMember by')
    have eq c (hc : M.mem c C) : M.mem c x ↔ M.mem c y := by
      obtain_dep ⟨q,hq,cq⟩ := pr.1.2.2 _ hc
      have pull := read_pull Z pr (((emb.2.1 _ _).mp by').2) cq
      exact (col.2.2.2 _ _ px _ _ cq).trans
        (((((rep _ _).mp pb).2 q).trans (and_iff_right hq)).symm.trans pull.symm)
    exact Z.1.eq_of_same_members _ _ fun c =>
      ⟨fun h => (eq _ (hx.1 _ h).1).mp h,fun h => (eq _ (hy.1 _ h).1).mpr h⟩
  intro y
  refine (emb.2.2.2.1 y).trans ⟨?_,?_⟩
  · rintro ⟨b,by'⟩
    obtain_dep ⟨p,hp,pb⟩ := iso.2 _ (emb.1.function.input_mem_of_pairMember by')
    obtain_dep ⟨x,_,px⟩ := col.1.1.2.2 _ hp
    exact ⟨p,same _ _ _ _ pb by' px ▸ px⟩
  rintro ⟨p,py⟩
  obtain_dep ⟨b,hb,pb⟩ := iso.1.1.2.2 _ (col.1.1.input_mem_of_pairMember py)
  obtain_dep ⟨x,_,bx⟩ := emb.1.function.2.2 _ hb
  exact ⟨b,(same _ _ _ _ pb bx py).symm ▸ bx⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation

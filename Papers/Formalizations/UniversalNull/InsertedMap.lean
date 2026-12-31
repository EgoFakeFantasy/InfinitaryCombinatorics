import Formalizations.UniversalNull.LabelledTube
import Formalizations.UniversalNull.CompletionPull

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
open Forest RandomInput Insertion
variable {Φ Ψ Λ Φ' Ψ' Λ' Z₀ Z₁ : M.Domain}
variable (alg : BooleanZF.Cba_d pairs D V z) (big : BooleanZF.Boolean_d pairs A S o)
    (hom : BooleanZF.Cbh_d pairs D V z A S o F)
    (mono : ∀ x y t, ent x t F → ent y t F → x = y)
variable (tag : TaggedTop_d pairs u R A S o Λ)
    (nz : ∀ a, M.mem a u → a ≠ B)
variable (ro : Regular_d M C K D V z)
    (hk : M.mem k w) (eval : Evaluates_d M w P d O p E C D L N)

variable (M : Structure.{u}) in
set_predicate FirstColumn_d / firstColumn_m (d C D F Λ S R) in M :=
  ⟪∀ q ∈ d, ∃ X ∈ D,
    (∀ x ∈ C, ∀ l, kpair_sat_l(x,q,l) → x ∈ X) ∧
    ∀ y Y U, entry_sat_l(X,U,F) → entry_sat_l(y,Y,Λ) → entry_sat_l(Y,U,S) → entry_sat_l(y,q,R)⟫

include hw py alg big hom mono tag nz ro hk eval in
theoremₛ inserted_map (dst : Cond_order_d M C K C) (hc : M.mem c C)
    (high : ∀ x, M.mem x C → ent x c K)
    (step : Two_step_d M d O d p E f g C K)
    (columns : FirstColumn_d M d C D F Λ S R)
    (support : SampleSupport_d pairs w P μ s R e J k A S o Φ Ψ Λ')
    (copy : M.IsSetBijectionFromTo pairs I s t)
    (old : ∀ l U, ent l U Λ → ∀ r, M.mem r e → ent l r R → ∃ X, ent r X Φ ∧ ent U X S)
    (petal : ∀ l U, ent l U Λ → ∀ q q', ent q q' I → ent l q' R → ∃ Y, ent q Y Ψ ∧ ent U Y S)
    (input : ∀ Y Z₀ Z₁, ent Y Z₀ N → ent Z₀ Z₁ F → ent Y Z₁ Λ') :
    ∃ W, Reg_map_d M C K C u R B W ∧
      (∀ x y z, ent x y W → ent x z W → y = z) ∧
      (∀ x y q r, ent x y W → KPair_d M x q r → ent y q R) ∧
      LabelOverlap_d pairs w P μ s I R u e J k d O p E L C W := by
  obtain_dep ⟨H,fh,reg,_,pr⟩ := completion_principal Z dst hc high ro
  obtain_dep ⟨W,fw,rule⟩ := labelled_image Z hom mono reg fh tag
  refine ⟨W,labelled_regular Z alg big hom reg tag fw rule nz,fw.1.2,?_,
    labelled_overlap Z hw py alg big hom tag rule pr ro hk eval support copy old petal input⟩
  intro x y q r xy xr
  have hx := fw.input_mem_of_pairMember xy
  obtain_dep ⟨X,hX,col,desc⟩ := columns q ((two_step_mem_l step xr).mp hx).2.1.1
  obtain_dep ⟨U,_,xu⟩ := hom.function.2.2 _ hX
  obtain_dep ⟨Y,hy,yY⟩ := tag.1.1.2.2 _ (fw.output_mem_of_pairMember xy)
  exact desc _ _ _ xu yY (labelled_below Z alg big hom tag rule pr ro xy
    (col _ hx _ xr) hX xu ((tag.2.2.2 _ _ _ _ yY yY).mpr (big.order.refl _ hy)) yY)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation

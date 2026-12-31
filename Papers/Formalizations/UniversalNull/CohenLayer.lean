import Formalizations.UniversalNull.Ground
import Formalizations.UniversalNull.PlacedTemplate
import Formalizations.UniversalNull.ActionGeneration

/-! The alphabet, the strings, the completed carrier, its order graph and its countable automorphism group all belong to H(k). -/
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
variable {θ θ₀ θ₁ Δ Λ Γ Ψ Φ Ω Θ : M.Domain}
variable (oc : M.IsOrdinal c) (sk : M.IsCardinalSuccessor pairs k a)
variable {F₀ F₁ N₀ N₁ R₀ R₁ D₀ D₁ H₀ H₁ h₀ h₁ v₀ v₁ : M.Domain}
variable (col : M.IsSetInjectionFromTo pairs Λ D k)
variable (idx : ∀ i, M.mem i I ↔ Layout_d pairs c u Λ i)
open Forest Insertion
variable (reg : M.IsRegularCardinal pairs k) (wk : M.mem w k) (layer : H_d pairs k Γ)
open BooleanZF Support Compression

include hw reg wk layer in
theoremₛ book_in_layer (sa : Ground.Level_d pairs w a) (ak : M.mem a k)
    (py : pow P w) (book : Book_d M w P T) : M.mem T Γ := by
  have wh := ZF.h_ordinal_l pairs zf reg.isLimitOrdinal layer wk
  obtain_dep ⟨C,f,cp,bj⟩ := sa.2.1
  obtain rfl := Z.1.eq_of_same_members P C fun x => (py x).trans (cp x).symm
  have ph := ZFC.h_small_closed_l pairs Z hw reg wk layer
    (show M.MemberSubset P Γ from fun x hx =>
      ZF.h_subsets_l pairs zf reg.isLimitOrdinal layer wh _ ((py _).mp hx)) ak ⟨f,bj.1⟩
  exact ZFC.h_small_closed_l pairs Z hw reg wk layer
    (fun x hx => ZF.h_subsets_l pairs zf reg.isLimitOrdinal layer ph _ ((book _).mp hx).1)
    wk (countable_book Z hw py book)

include hw reg wk layer in
theoremₛ strings_in_layer (th : M.mem T Γ) (alphabet : prod Y T w)
    (strings : ∀ p, M.mem p F ↔ Fn_d pairs w w Y p) (count : card F w) : M.mem F Γ := by
  have wh := ZF.h_ordinal_l pairs zf reg.isLimitOrdinal layer wk
  have yh := ZFC.h_product_l Z hw reg wk layer th wh alphabet
  refine ZFC.h_small_closed_l pairs Z hw reg wk layer ?_ wk count
  intro p hp
  have code := (strings _).mp hp
  apply ZFC.h_relation_l Z hw reg wk layer wh yh
  intro t ht
  obtain_dep ⟨x,y,xy⟩ := code.1.1.1 _ ht
  obtain ⟨hx,hy⟩ := code.1.2 _ _ ⟨_,xy,ht⟩
  exact ⟨x,hx,y,hy,xy⟩

include hw reg wk layer in
theoremₛ group_in_layer (ah : M.mem A Γ) (count : card G w) (grp : AutGroup_d M A R G) :
    M.mem G Γ := by
  refine ZFC.h_small_closed_l pairs Z hw reg wk layer ?_ wk count
  intro g hg
  apply ZFC.h_relation_l Z hw reg wk layer ah ah
  intro t ht
  obtain_dep ⟨x,y,xy⟩ := (grp.1 _ hg).graph _ ht
  obtain ⟨hx,hy⟩ := (grp.1 _ hg).domain _ _ ⟨_,xy,ht⟩
  exact ⟨x,hx,y,hy,xy⟩

include hw reg wk layer in
theoremₛ regular_in_layer (ch : M.mem C Γ) (ak : M.mem a k) (size : card A a)
    (ro : Regular_d M C S A R z) :
    M.mem A Γ ∧ ∃ B, M.mem B Γ ∧ ∀ x y, ent x y R ↔ ent x y B := by
  have ah := ZFC.h_small_closed_l pairs Z hw reg wk layer
    (show M.MemberSubset A Γ from fun x hx =>
      ZF.h_subsets_l pairs zf reg.isLimitOrdinal layer ch _ fun _ hp => (((ro.1 _).mp hx).1 _ hp).1)
    ak size
  obtainₛ B,gr,read := ⟪x,y ∈ A | x ⊆ y⟫ using pairs
  refine ⟨ah,B,ZFC.h_relation_l Z hw reg wk layer ah ah ?_,
    fun x y => (ro.2.2 _ _).trans (read _ _).symm⟩
  intro t ht
  obtain_dep ⟨x,y,txy⟩ := gr.1 _ ht
  obtain ⟨hx,hy,_⟩ := (read _ _).mp ⟨t,txy,ht⟩
  exact ⟨x,hx,y,hy,txy⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation

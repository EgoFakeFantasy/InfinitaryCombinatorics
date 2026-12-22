import Formalizations.UniversalNull.PathMap

/-! For two corresponding subalgebras, restrict the ambient embedding on actual elements. The restricted square preserves all state names on the smaller source. -/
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
open BooleanZF Compression Insertion Support
variable {A' B' T' H' V' D' Q' C' U' S' b' c' R' X' Y' z' f' g' h' I' : M.Domain}
open Forest Samples
variable (alg : Cba_d pairs H T z) (left : Old_d pairs H T z Q)
    (mid : Old_d pairs H T z A) (sub : M.MemberSubset Q A)
    (big : Cba_d pairs H' T' z') (left' : Old_d pairs H' T' z' Q')
    (mid' : Old_d pairs H' T' z' A') (sub' : M.MemberSubset Q' A')
    (hom : Cbh_d pairs H T z H' T' z' F)
    (inj : ∀ x y t, ent x t F → ent y t F → x = y)

include hw alg left mid big left' mid' hom inj in
theoremₛ ambient_descent (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (first : PricesOver_d pairs w T z Q H) (second : PricesOver_d pairs w T z A H)
    (full : PathMap_d pairs w T z Q H T' z' Q' H' F)
    (into : ∀ x y, ent x y F → M.mem x A → M.mem y A') :
    PathMap_d pairs w T z Q A T' z' Q' A' F := by
  intro D V b C S c f D' V' b' C' S' c' f' src dst
  have whole := whole_old Z H T z
  have whole' := whole_old Z H' T' z'
  have live := (src.1.1.1 _).mp src.1.2.2.1
  have live' := (dst.1.1.1 _).mp dst.1.2.2.1
  obtain_dep ⟨U,R,u,hi⟩ := positive_carrier Z alg whole ⟨b,left.1 _ live.1,live.2⟩
  obtain_dep ⟨U',R',u',hi'⟩ := positive_carrier Z big whole' ⟨b',left'.1 _ live'.1,live'.2⟩
  obtain_dep ⟨g,pg⟩ := cut_adjoint Z alg mid whole mid.1 src.2.1 hi
  obtain_dep ⟨h,ph⟩ := cut_adjoint Z alg left whole left.1 src.1 hi
  obtain_dep ⟨g',pg'⟩ := cut_adjoint Z big mid' whole' mid'.1 dst.2.1 hi'
  obtain_dep ⟨h',ph'⟩ := cut_adjoint Z big left' whole' left'.1 dst.1 hi'
  obtain_dep ⟨L,K,low,high,face,price⟩ :=
    full _ _ _ _ _ _ _ _ _ _ _ _ _ _ ⟨src.1,hi,ph⟩ ⟨dst.1,hi',ph'⟩
  obtain_dep ⟨q,J,adj,read⟩ := closed_section Z alg big mid mid' hom inj into src.2.1.1 dst.2.1.1
  obtain_dep ⟨I,sec,id⟩ := pg.2
  obtain_dep ⟨I',sec',id'⟩ := pg'.2
  have passage : Intermediate_d pairs D V C S U R f g h I :=
    ⟨part_order Z alg mid.1 src.2.1.1,src.2.2.1,pg.1,sec,
      cut_adjoint_compose Z src.1 src.2.2 pg ph (closed_algebra Z alg left)⟩
  have passage' : Intermediate_d pairs D' V' C' S' U' R' f' g' h' I' :=
    ⟨part_order Z big mid'.1 dst.2.1.1,dst.2.2.1,pg'.1,sec',
      cut_adjoint_compose Z dst.1 dst.2.2 pg' ph' (closed_algebra Z big left')⟩
  have along x y a (xy : ent x y I) (ya : ent y a K) : ∃ t, ent x t J ∧ ent t a I' := by
    obtain ⟨hx,rfl⟩ := (id _ _).mp xy
    have xa := (read _ _).mpr ⟨hx,((high _ _).mp ya).2⟩
    exact ⟨a,xa,(id' _ _).mpr ⟨adj.2.1.output_mem_of_pairMember xa,rfl⟩⟩
  have descend := path_reduction Z enum onto w D V b C S c U R f g h I hw passage
    src.2.1.2.2.1 src.2.1.2.2.2 (first _ _ _ _ _ _ _ ⟨src.1,hi,ph⟩)
    (second _ _ _ _ _ _ _ ⟨src.2.1,hi,pg⟩) D' V' b' C' S' U' R' f' g' h' I' L K J
    (part_order Z big left'.1 dst.1.1) dst.1.2.2.1 dst.1.2.2.2 passage' face price
    ⟨q,adj⟩ along
  exact ⟨L,J,low,read,descend.2.2⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation

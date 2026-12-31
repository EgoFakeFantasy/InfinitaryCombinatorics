import Formalizations.UniversalNull.CarriedCut
import Formalizations.UniversalNull.AmbientPaths
import Formalizations.UniversalNull.PaidLeg

/-! Transport every old cut under a single paid embedding, including its particular relative states. -/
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
variable {D' V' b' U' T' c' C' S' R' A' z' H' Q' g' f' : M.Domain}
variable (alg : Cba_d pairs H T z) (left : Old_d pairs H T z Q)
    (big : Cba_d pairs H' T' z) (hom : Cbh_d pairs H T z H' T' z F)
    (inj : ∀ x y t, ent x t F → ent y t F → x = y)
    (paid : PaidLeg_d pairs w H T z H' T' z F)

variable (M : Structure.{u}) in
set_predicate ExactImage_d / exactImage_m (Q F Q₁) in M :=
  ⟪∀ y, y ∈ Q₁ ↔ ∃ x ∈ Q, entry_sat_l(x,y,F)⟫

include alg left big hom in
theoremₛ exact_image : ∃ Q', Old_d pairs H' T' z Q' ∧ ExactImage_d M Q F Q' := by
  obtain_dep ⟨L,h,read⟩ := closed_embedding Z alg big left (whole_old Z H' T' z) hom
    (fun _ _ xy _ => hom.function.output_mem_of_pairMember xy)
  obtainₛ U,ran := ⟪ranₛ(L)⟫ via h.function.1, h.function.2.1
  exact ⟨U,complete_image Z (closed_algebra Z alg left) big h ran,
    fun y => (ran _).trans (exists_congr fun _ => read _ _)⟩

include hw alg left big hom inj paid in
theoremₛ leg_path (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (old : Old_d pairs H' T' z Q') (img : ExactImage_d M Q F Q') :
    PathMap_d pairs w T z Q H T' z Q' H' F := by
  intro D V b C S c f D' V' b' C' S' c' g src dst
  obtain_dep ⟨r,I,hi,high,fa⟩ := paid_leg_at Z alg big paid src.2.1 dst.2.1
  obtain_dep ⟨q,L,lo,low⟩ := closed_section Z alg big left old hom inj
    (fun x y xy hx => (img y).mpr ⟨x,hx,xy⟩) src.1.1 dst.1.1
  have lift x y (xy : ent x y L) : ent x y I := by
    obtain ⟨hx,v⟩ := (low _ _).mp xy
    obtain ⟨h,n⟩ := (src.1.1.1 _).mp hx
    exact (high _ _).mpr ⟨(src.2.1.1.1 _).mpr ⟨left.1 _ h,n⟩,v⟩
  have surj y (hy : M.mem y D') : ∃ x, ent x y L := by
    obtain ⟨h,n⟩ := (dst.1.1.1 _).mp hy
    obtain_dep ⟨x,hx,xy⟩ := (img y).mp h
    have nz : x ≠ z := by
      intro eq
      subst x
      exact n (hom.function.1.2 _ _ _ xy hom.zero)
    exact ⟨x,(low _ _).mpr ⟨(src.1.1.1 _).mpr ⟨hx,nz⟩,xy⟩⟩
  exact ⟨L,I,low,high,carried_square Z hw (closed_algebra Z alg left) src.1 src.2.2
    (closed_algebra Z big old) dst.1 dst.2.2 lo hi lift surj enum onto
    (part_order Z alg (fun _ h => h) src.2.1.1)
    (part_order Z big (fun _ h => h) dst.2.1.1) src.2.1.2.2.1 src.2.1.2.2.2 fa⟩

include hw alg left big hom inj paid in
theoremₛ copy_prices (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (live : ∃ p, M.mem p H ∧ p ≠ z) (prices : PricesOver_d pairs w T z Q H) :
    ∃ Q', Old_d pairs H' T' z Q' ∧ ExactImage_d M Q F Q' ∧
      PathMap_d pairs w T z Q H T' z Q' H' F ∧ PricesOver_d pairs w T' z Q' H' := by
  obtain_dep ⟨Q',old,img⟩ := exact_image Z alg left big hom
  have move := leg_path Z hw alg left big hom inj paid enum onto old img
  exact ⟨Q',old,img,move,prices_forward Z alg left (whole_old Z H T z) left.1
    big old (whole_old Z H' T' z) enum onto live move prices⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation

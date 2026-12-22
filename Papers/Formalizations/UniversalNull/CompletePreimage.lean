import Formalizations.UniversalNull.CompleteImage

/-! Pull an internal complete subalgebra back along a complete homomorphism. -/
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

open Compression

theoremₛ complete_preimage (hom : BooleanZF.Cbh_d pairs K S z A R z F)
    (closed : Old_d pairs A R z Y) :
    ∃ N, Old_d pairs K S z N ∧ ∀ a x, ent a x F → (M.mem a N ↔ M.mem x Y) := by
  obtainₛ N,cut := ⟪a ∈ K | ∃ x ∈ Y, entry_sat_l(a,x,F)⟫
  have read a x (ax : ent a x F) : M.mem a N ↔ M.mem x Y := by
    refine (cut _).trans ⟨?_,fun xy => ⟨hom.function.input_mem_of_pairMember ax,x,xy,ax⟩⟩
    rintro ⟨_,y,hy,ay⟩
    exact hom.function.1.2 _ _ _ ay ax ▸ hy
  have nk : M.MemberSubset N K := fun a ha => ((cut _).mp ha).1
  refine ⟨N,⟨nk,?_,?_,?_⟩,read⟩
  · intro E en a sup
    obtain ⟨x,hx,ax⟩ := hom.function.2.2 a sup.1
    obtainₛ L,im := ⟪y ∈ Y | ∃ b ∈ E, entry_sat_l(b,y,F)⟫
    obtain ⟨upper,least⟩ := hom.sup E a x (fun _ h => nk _ (en _ h)) sup ax
    refine (read _ _ ax).mpr (closed.2.1 L (fun _ h => ((im _).mp h).1) x ⟨hx,?_,?_⟩)
    · intro y hy
      obtain ⟨_,b,be,by'⟩ := (im _).mp hy
      exact upper _ _ be by'
    intro d hd bound
    exact least d hd fun b y be by' => bound y ((im _).mpr
      ⟨(read _ _ by').mp (en _ be),b,be,by'⟩)
  · intro a an b bn d meet
    obtain ⟨_,x,hx,ax⟩ := (cut _).mp an
    obtain ⟨_,y,hy,by'⟩ := (cut _).mp bn
    obtain ⟨v,_,dv⟩ := hom.function.2.2 d meet.1
    exact (read _ _ dv).mpr (closed.2.2.1 _ hx _ hy _ (hom.meet _ _ _ _ _ _ ax by' dv meet))
  intro a an n neg
  obtain ⟨_,x,hx,ax⟩ := (cut _).mp an
  obtain ⟨y,_,ny⟩ := hom.function.2.2 n neg.1
  exact (read _ _ ny).mpr (closed.2.2.2 _ hx _ (hom.neg _ _ _ _ ax ny neg))

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation

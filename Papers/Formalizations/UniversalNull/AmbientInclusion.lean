import Formalizations.UniversalNull.PositiveCarrier
import Formalizations.UniversalNull.PriceRestriction

/-! Actual inclusions and inherited probability tables, with a common order relation and a common zero. -/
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

include alg left mid sub in
theoremₛ old_inside : Old_d pairs A T z Q := by
  have small := closed_algebra Z alg mid
  refine ⟨sub,?_,?_,?_⟩
  · intro X xq x bs
    exact left.2.1 X xq x (closed_sup_ambient Z alg mid (fun _ h => sub _ (xq _ h)) bs)
  · intro x hx y hy t meet
    obtain_dep ⟨s,cut⟩ := alg.meet x y (left.1 _ hx) (left.1 _ hy)
    obtain rfl := (closed_meet Z mid (sub _ hx) (sub _ hy) cut).unique_l pairs small.order meet
    exact left.2.2.1 _ hx _ hy _ cut
  intro x hx t neg
  obtain_dep ⟨s,n⟩ := alg.imp x z (left.1 _ hx) alg.bot_mem
  obtain rfl := (closed_imp Z alg mid (sub _ hx) n (mid.2.2.2 _ (sub _ hx) _ n)
    (fun _ _ => Iff.rfl)).unique_l pairs small.order neg
  exact left.2.2.2 _ hx _ n

include alg left mid sub in
theoremₛ ambient_inclusion :
    ∃ F, Cbh_d pairs Q T z A T z F ∧ ∀ x y, ent x y F ↔ M.mem x Q ∧ y = x := by
  obtain_dep ⟨I,id,law⟩ := complete_identity Z alg
  obtain_dep ⟨F,hom,read⟩ := closed_embedding Z alg alg left mid id
    (fun _ _ xy hx => ((law _ _).mp xy).2.symm ▸ sub _ hx)
  exact ⟨F,hom,fun x y => (read _ _).trans
    ⟨fun h => ⟨h.1,((law _ _).mp h.2).2⟩,
      fun h => ⟨h.1,(law _ _).mpr ⟨left.1 _ h.1,h.2⟩⟩⟩⟩

include alg left in
theoremₛ ambient_price (pd : Probability_d pairs w H T z σ) :
    ∃ τ, Probability_d pairs w Q T z τ ∧ ∀ x r, ent x r τ ↔ M.mem x Q ∧ ent x r σ := by
  obtain_dep ⟨L,inc,id⟩ := ambient_inclusion Z alg left (whole_old Z _ _ _) left.1
  obtain_dep ⟨τ,price,comp⟩ := restrict_price Z (closed_algebra Z alg left).toBoolean_d
    alg.toBoolean_d inc.toBh_d (fun _ _ _ xt yt =>
      ((id _ _).mp xt).2.symm.trans ((id _ _).mp yt).2) pd
  refine ⟨τ,price,fun x r => (comp _ _).trans ⟨?_,?_⟩⟩
  · rintro ⟨y,xy,yr⟩
    obtain ⟨hx,rfl⟩ := (id _ _).mp xy
    exact ⟨hx,yr⟩
  exact fun h => ⟨x,(id _ _).mpr ⟨h.1,rfl⟩,h.2⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation

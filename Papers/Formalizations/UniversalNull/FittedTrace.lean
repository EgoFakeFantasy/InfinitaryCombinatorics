import Formalizations.UniversalNull.OverlapTrace
import Formalizations.UniversalNull.HalfTest
import Formalizations.UniversalNull.DiagonalOldClopen

/-! Reflect a fitted clopen partition along a check embedding. The finite
comparison uses a common internal word length, even for nonstandard models. -/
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
open Prefix RandomInput Forest Insertion
variable {Φ Ψ Λ Ξ Δ Θ Φ₁ Ψ₁ Λ₁ Δ₁ y₁ B₁ G₁ H₁ N₁ O₁ : M.Domain}
variable {N₀ : Structure.{u}} (Z' : N₀.Models ZFC) (ι : M.Domain → N₀.Domain)
  (inj : Function.Injective ι) (all : ∀ q v, N₀.mem v (ι q) ↔ ∃ x, M.mem x q ∧ ι x = v)
  (nat : N₀.IsOmega (ι w)) {P' A' B' X' Y' U' V' K' W' : N₀.Domain}
  (py' : N₀.IsPowerSetOf P' (ι w))
local_alias "tar" => kpair_interpretation_l N₀ Z'.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l Z')))
local_alias "member" => image_member_l ι inj all

include Z hw py Z' inj all nat in
theoremₛ fits_trace (cx : Clopen_d M w P X) (cy : Clopen_d M w P Y)
    (tx : ∀ x, M.mem x P → (N₀.mem (ι x) X' ↔ M.mem x X))
    (ty : ∀ x, M.mem x P → (N₀.mem (ι x) Y' ↔ M.mem x Y))
    (fit : Fits_d tar (ι w) X' Y') : Fits_d pairs w X Y := by
  obtain_dep ⟨n',hn',f,ff,tail⟩ := fit
  obtain_dep ⟨n,hn,rfl⟩ := (all _ _).mp hn'
  obtain_dep ⟨i,hi,dx,dy⟩ := common Z hw cx cy
  obtain_dep ⟨m,hm,im,nm⟩ := join_nat Z hw hi hn
  obtain_dep ⟨U,wx⟩ := words Z m X
  obtain_dep ⟨V,wy⟩ := words Z m Y
  obtainₛ W,pw := ⟪𝒫(m)⟫
  have fu : fin U := ZF.finite_subset_l pairs zf (small_words Z hw hm pw)
    (fun x h => (pw x).mpr ((wx x).mp h).2)
  exact fits_of_words Z hw py hm cx cy (later dx im) (later dy im) wx wy
    ((RandomCode.finite_le Z Z' ι inj all hw nat fu).mp (fits_words Z'
      (check_words Z Z' ι inj all hw nat py cx.1 tx hm wx)
      (check_words Z Z' ι inj all hw nat py cy.1 ty hm wy)
      ((subset_iff ι inj all).mpr nm) ff tail))

theoremₛ trace_parts (cu : Clopen_d M w P U)
    (tu : ∀ x, M.mem x P → (N₀.mem (ι x) U' ↔ M.mem x U))
    (cx : Clopen_d M w P X) (cy : Clopen_d M w P Y)
    (tx : ∀ x, M.mem x P → (N₀.mem (ι x) X' ↔ M.mem x X))
    (ty : ∀ x, M.mem x P → (N₀.mem (ι x) Y' ↔ M.mem x Y))
    (part : TwoParts_d N₀ U' X' Y') : TwoParts_d M U X Y := by
  refine ⟨?_,fun x hx hy => part.2 _ ((tx x (cx.1 x hx)).mpr hx) ((ty x (cy.1 x hy)).mpr hy)⟩
  intro x
  by_cases h : M.mem x P
  · rw [← tu x h,← tx x h,← ty x h,part.1]
  exact iff_of_false (fun a => h (cu.1 x a)) (fun a => h (a.elim (cx.1 x) (cy.1 x)))

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation

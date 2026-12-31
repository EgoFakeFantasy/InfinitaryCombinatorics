import Formalizations.UniversalNull.CoreHalf
import Formalizations.UniversalNull.StageRead
import Formalizations.UniversalNull.DominantCell
import Formalizations.UniversalNull.Majority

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

include Z hw py in
theoremₛ positive_of_high (cu : Clopen_d M w P U)
    (high : ¬ AtMostHalf_d pairs w P U X) : ¬ Null_d pairs w P X := by
  intro nul
  obtainₛ E,empty := ⟪∅[M]⟫
  apply high
  apply half_almost Z hw py (no_hits_half Z hw (s := E) cu (fun x h => (empty x h).elim))
  intro k hk
  obtain_dep ⟨O,op,lt,sub⟩ := nul.2 k hk
  exact ⟨O,⟨op,lt⟩,fun x hx _ => sub x hx⟩

include Z hw py Z' inj all nat py' in
theoremₛ core_majority (book : ClosedBook_d M w P K)
    (c : Cores_d N₀ (ι w) P' (ι K) (ι X) X') (mx : Meas_d pairs w P X)
    (ev : Expand_d M w P U V) (cv : Clopen_d M w P V)
    (ex : Expand_d N₀ (ι w) P' (ι U) V') (cv' : Clopen_d N₀ (ι w) P' V')
    (sub : Almost_d pairs w P s X) (maj : Majority_d pairs w U s) :
    ¬ Null_d tar (ι w) P' X' ∧ Majority_d tar (ι w) (ι U) X' := by
  have tr (x) (hx : M.mem x P) : N₀.mem (ι x) V' ↔ M.mem x V := by
    have hx' := (py' (ι x)).mpr ((subset_iff ι inj all).mpr ((py x).mp hx))
    rw [ex _,ev _,and_iff_right hx,and_iff_right hx',image_tree_iff ι inj all]
  have high : ¬ AtMostHalf_d tar (ι w) P' V' X' := fun low =>
    maj P V py ev (half_almost Z hw py (core_half Z hw py Z' ι inj all nat py'
      book c mx cv tr low) sub)
  exact ⟨positive_of_high Z' nat py' cv' high,(majority_iff Z' py' ex).mpr high⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation

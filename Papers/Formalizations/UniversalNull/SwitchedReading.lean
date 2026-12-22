import Formalizations.UniversalNull.SwitchedVotes
import Formalizations.UniversalNull.ConditionalEstimate

/-! Switching a digit table preserves its readings inside the mask and makes all digits vanish outside. -/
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
open Samples Samples.Pricing Samples.Average Samples.Mesh Birth BooleanZF
open Forest Insertion Samples.Disintegration RandomInput
variable (tab : Pricing.Table_d M w A B T) (hx : M.mem x A)
    (sw : SwitchedTable_d pairs w A B S z W T Q) (st : State_d pairs B S z U)
    (rd : Reading_d pairs w Q U x r)

include tab hx sw st rd in
theoremₛ reading_on_mask (yes : M.mem W U) : Reading_d pairs w T U x r := by
  refine ⟨rd.1,?_⟩
  intro n hn k hk
  obtain_dep ⟨X,_,mx,xx⟩ := tab _ hx _ hn _ hk
  obtain_dep ⟨Y,_,my,yy⟩ := sw.1 _ hx _ hn _ hk
  have iff := ((sw.2 _ hx _ hn _ hk _ _ mx my).2 _ st).1 yes
  rw [rd.2 _ hn _ hk]
  exact ⟨fun ⟨_,hu,mu⟩ => ⟨X,iff.mp ((yy _ mu).symm ▸ hu),mx⟩,
    fun ⟨_,hu,mu⟩ => ⟨Y,iff.mpr ((xx _ mu).symm ▸ hu),my⟩⟩

include tab hx sw st rd in
theoremₛ reading_off_mask (no : ¬ M.mem W U) (n : Mesh Z hw) : digit rd.1 n = 0 := by
  obtain_dep ⟨Y,yu,my⟩ := (rd.2 _ n.mem _ (digit rd.1 n).mem).mp (digit_entry rd.1 n)
  obtain_dep ⟨X,_,mx,_⟩ := tab _ hx _ n.mem _ (digit rd.1 n).mem
  have zero := (((sw.2 _ hx _ n.mem _ (digit rd.1 n).mem _ _ mx my).2 _ st).2 no).mp yu
  exact Mesh.ext (Z.1.eq_of_same_members _ _ fun i => iff_of_false (zero i) (Mesh.empty i))

theoremₛ vanishing_total (p : Profile_d pairs w J f) (n : Mesh Z hw) (fd : fin J)
    (zero : ∀ j, ∀ hj : M.mem j J, term Z p n hj = 0) :
    total Z p n (fun _ h => h) fd = 0 := by
  have l := sum_bound Z p p p p n 1 n 0 0 n 0 n 0 0 (fun _ h => h) fd (by
    intro j hj
    simp only [zero j hj,zero_mul,add_zero,le_refl])
  exact le_antisymm (by simpa only [mul_one,mul_zero,add_zero] using l) (nonneg _)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation

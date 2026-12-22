import Formalizations.UniversalNull.IteratedCores
import Formalizations.UniversalNull.CoreBridge

/-! One-sided comparison of the direct and iterated images on random algebras. The argument does not identify the two sets of points literally. -/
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
open Forest Insertion YesMetaZFC.SetTheory.InnerModel
variable {N₁ : Structure.{u}} (Z' : N₁.Models ZFC) (ι : M.Domain → N₁.Domain)
    (inj : Function.Injective ι) (full : ∀ q v, N₁.mem v (ι q) ↔ ∃ x, M.mem x q ∧ ι x = v)
local_alias "target" => kpair_interpretation_l N₁ Z'.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l Z')))
local_alias "edge" => image_entry_iff_l ι inj full (KP.exists_pair kp) Z'.1
local_alias "im" => image_member_l ι inj full
open Samples Samples.Mesh Samples.Pricing Samples.Average Birth
open RandomInput
variable {N₂ : Structure.{u}} (Z₂ : N₂.Models ZFC) (j : N₁.Domain → N₂.Domain)
    (ji : Function.Injective j) (jf : ∀ a y, N₂.mem y (j a) ↔ ∃ x, N₁.mem x a ∧ j x = y)
local_alias "ip" => fun {N : Structure.{u}} (zz : N.Models ZFC) =>
  kpair_interpretation_l N zz.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l zz)))
local_alias "comp" => fun x => j (ι x)
variable {P' D' V' B' S' z' g' K' a' : N₁.Domain}
    {P₂ D₂ V₂ B₂ S₂ z₂ g₂ a₂ c₂ : N₂.Domain}
    (nat : N₁.IsOmega (ι w)) (py' : N₁.IsPowerSetOf P' (ι w))
    (nat₂ : N₂.IsOmega (j (ι w))) (py₂ : N₂.IsPowerSetOf P₂ (j (ι w)))
    (rnd : Full_d pairs w P D V) (rnd' : Full_d target (ι w) P' D' V')
    (rnd₂ : Full_d (ip Z₂) (j (ι w)) P₂ D₂ V₂)
    (book : ClosedBook_d M w P K) (book' : ClosedBook_d N₁ (ι w) P' K')

include full jf in
theoremₛ composite_full (a : M.Domain) (y : N₂.Domain) :
    N₂.mem y (j (ι a)) ↔ ∃ x, M.mem x a ∧ j (ι x) = y := by
  rw [jf]
  constructor
  · rintro ⟨q,hq,rfl⟩
    obtain ⟨x,hx,rfl⟩ := (full _ _).mp hq
    exact ⟨x,hx,rfl⟩
  exact fun ⟨x,hx,h⟩ => ⟨ι x,(full _ _).mpr ⟨x,hx,rfl⟩,h⟩

include Z Z' Z₂ inj full ji jf hw py nat py' nat₂ py₂ rnd rnd' rnd₂ book book' in
theoremₛ core_path_sub (first : CoreImage Z Z' ι w P D K P' D' a a')
    (second : CoreImage Z' Z₂ j (ι w) P' D' K' P₂ D₂ a' a₂)
    (direct : CoreImage Z Z₂ comp w P D K P₂ D₂ a c₂) : N₂.MemberSubset c₂ a₂ := by
  obtain_dep ⟨X,U,mx,xa,cu,uc⟩ := direct
  obtain_dep ⟨Y,cy⟩ := cores Z' (ι w) P' (ι K) (ι X)
  have my := core_meas Z Z' ι inj full hw py nat py' book cy mx
  obtain_dep ⟨b,_,by'⟩ := event_of_meas Z' nat rnd' my
  obtain_dep ⟨W,cw⟩ := cores Z₂ (j (ι w)) P₂ (j K') (j Y)
  have mw := core_meas Z' Z₂ j ji jf nat py' nat₂ py₂ book' cw my
  obtain_dep ⟨d,_,wd⟩ := event_of_meas Z₂ nat₂ rnd₂ mw
  have old : CoreImage Z Z' ι w P D K P' D' a b := ⟨X,Y,mx,xa,cy,by'⟩
  have via : CoreImage Z' Z₂ j (ι w) P' D' K' P₂ D₂ b d := ⟨Y,W,my,by',cw,wd⟩
  have ba := lifted_order Z Z' ι inj full hw py nat py' rnd rnd' book old first (fun _ h => h)
  have da := lifted_order Z' Z₂ j ji jf nat py' nat₂ py₂ rnd' rnd₂ book' via second ba
  have ok : ∀ T, N₁.mem T (ι K) → N₁.MemberSubset T P' := by
    intro T hT
    obtain ⟨T,h,rfl⟩ := (full _ _).mp hT
    intro y hy
    obtain ⟨y,hy₀,rfl⟩ := (full _ _).mp hy
    exact (py' _).mpr ((image_subset_iff_l ι inj full).mpr ((py _).mp (((book _).mp h).1 _ hy₀)))
  have uw := iterated_cores Z' Z₂ j ji jf book' cy ok cu cw
  have mu := core_meas Z Z₂ comp (ji.comp inj) (composite_full ι full j jf) hw py nat₂ py₂ book cu mx
  have cd := (represents_order Z₂ nat₂ rnd₂ mu uc wd).mpr (almost_incl Z₂ nat₂ P₂ uw)
  exact fun x h => da x (cd x h)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation

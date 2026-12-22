import Formalizations.UniversalNull.DirectedPrices

/-! Cancel the common smaller part in both conditional prices, using only the finite Boolean operations of the checked algebra. -/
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
open BooleanZF Compression Birth Samples RandomInput
variable (hw : M.IsOmega w) (alg : Cba_d pairs B S z)
local_alias "meetB" => Meet_d pairs B S
local_alias "negB" => fun x => Imp_d pairs B S x z
local_alias "supB" => Bsup_d pairs B S
open Samples.Mesh Samples.Pricing Forest Insertion
variable {N₀ : Structure.{u}} (Z' : N₀.Models ZFC) (ι : M.Domain → N₀.Domain)
    (inj : Function.Injective ι) (all : ∀ q v, N₀.mem v (ι q) ↔ ∃ x, M.mem x q ∧ ι x = v)
    (nat : N₀.IsOmega (ι w)) {f' g' s' t' : N₀.Domain}
local_alias "tar" => kpair_interpretation_l N₀ (And.left Z') (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l Z')))
local_alias "edge" => image_entry_iff_l ι inj all (KP.exists_pair kp) Z'.1
local_alias "im" => image_member_l ι inj all
variable (pf : Charge_d tar (ι w) (ι B) (ι S) (ι z) f')
    (pg : Charge_d tar (ι w) (ι B) (ι S) (ι z) g')

include hw alg inj all pf pg nat in
theoremₛ both_difference (hx : M.mem x B) (hy : M.mem y B) (yx : ent y x S)
    (neg : Imp_d pairs B S y z n) (m : meetB x n d)
    (eqx : EqualPrice_d N₀ f' g' (ι x)) (eqy : EqualPrice_d N₀ f' g' (ι y)) :
    EqualPrice_d N₀ f' g' (ι d) := by
  obtain ⟨dis,join⟩ := divide_event Z hw alg.toBoolean_d hx hy neg
    (meet_comm_d pairs (meet_of_le_l pairs alg.order hy hx yx)) m
  have diss := Birth.checked_meet Z Z' ι inj all dis
  have add := transfer_join Z Z' ι inj all join
  intro u v du dv
  obtain_dep ⟨a,_,xa⟩ := pf.1.choose_spec.2.2.2 _ ((im).mpr hx)
  obtain_dep ⟨b,_,xb⟩ := pg.1.choose_spec.2.2.2 _ ((im).mpr hx)
  obtain_dep ⟨r,_,yr⟩ := pf.1.choose_spec.2.2.2 _ ((im).mpr hy)
  obtain_dep ⟨s,_,ys⟩ := pg.1.choose_spec.2.2.2 _ ((im).mpr hy)
  have sum := pf.2.2 _ _ _ _ _ _ yr du xa diss add
  have sum' := pg.2.2 _ _ _ _ _ _ ys dv xb diss add
  have ab := eqx _ _ xa xb
  have rs := eqy _ _ yr ys
  exact ⟨Laws.cancel_mass Z' nat (pf.2.1 _ _ yr).1 (pf.2.1 _ _ du).1 (pf.2.1 _ _ xa).1
      (pg.2.1 _ _ ys).1 (pg.2.1 _ _ dv).1 (pg.2.1 _ _ xb).1 sum sum' rs.2 ab.1,
    Laws.cancel_mass Z' nat (pg.2.1 _ _ ys).1 (pg.2.1 _ _ dv).1 (pg.2.1 _ _ xb).1
      (pf.2.1 _ _ yr).1 (pf.2.1 _ _ du).1 (pf.2.1 _ _ xa).1 sum' sum rs.1 ab.2⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation

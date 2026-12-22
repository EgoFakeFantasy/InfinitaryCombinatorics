import Formalizations.UniversalNull.Charge
import Formalizations.UniversalNull.VoterPrice
import Formalizations.UniversalNull.ProfileIntegral
import Formalizations.UniversalNull.SampleMixture
import Formalizations.UniversalNull.CoupledQuotient

/-! Normalized finitely additive states may vanish on positive events. Average them before imposing strict positivity. -/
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
open Forest Insertion Samples
open Samples.Pricing Samples.Disintegration Birth Samples.Average Samples.Mesh

section
variable (I₀ : kpair_convention_l.Interpretation M)
set_predicate ChargeRow_d / chargeRow_m (w J F x g) in M using I₀ :=
  ⟪profile_sat_l(w,J,g) ∧ ∀ j ∈ J, ∀ f r, entry_sat_l(j,f,F) → entry_sat_l(j,r,g) →
    entry_sat_l(x,r,f)⟫

set_predicate StateMean_d / stateMean_m (r x H F J w) bound in M using I₀ :=
  ⟪∃ g, ChargeRow_d(w,J,F,x,g) ∧ mean_sat_l(w,H,g,r)⟫
end

variable (ff : fn F J Q) (charges : ∀ j f, ent j f F → Charge_d pairs w A R z f)
    (tr : Trials_d pairs w J I H) (ultra : FilterZF.Maximal_d (ℳ := M) I H)
include ff charges

theoremₛ charge_row (hx : M.mem x A) : ∃ g, ChargeRow_d pairs w J F x g := by
  obtainₛ P,space := ⟪w ⟶ w⟫ using pairs
  obtainₛ g,fg,read := ⟪j ∈ J ↦ r ∈ P | ∃ f, entry_sat_l(j,f,F) ∧ entry_sat_l(x,r,f)⟫ using pairs
  case total =>
    intro j hj
    obtain_dep ⟨f,_,jf⟩ := ff.2.2 _ hj
    obtain_dep ⟨_,_,fn⟩ := (charges _ _ jf).1
    obtain_dep ⟨r,_,xr⟩ := fn.2.2 _ hx
    exact ⟨r,f,jf,xr⟩
  case bound =>
    rintro j r _ ⟨f,jf,xr⟩
    exact (space _).mpr ((charges _ _ jf).2.1 _ _ xr).1.1
  case unique =>
    rintro j _ r s ⟨f,jf,xr⟩ ⟨h,jh,xs⟩
    obtain rfl := ff.1.2 _ _ _ jf jh
    obtain_dep ⟨_,_,fn⟩ := (charges _ _ jf).1
    exact fn.1.2 _ _ _ xr xs
  refine ⟨g,?_,?_⟩
  · intro j hj
    obtain_dep ⟨r,_,jr⟩ := fg.2.2 _ hj
    obtain_dep ⟨_,f,jf,xr⟩ := (read _ _).mp jr
    exact ⟨r,jr,((charges _ _ jf).2.1 _ _ xr).1,fun _ js => fg.1.2 _ _ _ js jr⟩
  intro j _ f r jf jr
  obtain_dep ⟨_,k,jk,xr⟩ := (read _ _).mp jr
  exact ff.1.2 _ _ _ jk jf ▸ xr

include hw tr in
theoremₛ charge_means : ∃ P h, M.IsFunctionSpace pairs P w w ∧ fn h A P ∧
    ∀ x r, ent x r h → StateMean_d pairs r x H F J w := by
  obtainₛ P,space := ⟪w ⟶ w⟫ using pairs
  let ρ := ((((Definable.nilEnv w).push w).push J).push F).push H
  let φ : BinarySchema 4 := {code := closedₛ[stateMean_m_freeClosed] stateMean_m}
  have read x r : φ.denote ρ x r ↔ StateMean_d pairs r x H F J w :=
    readₛ stateMean_sat_l pairs Z.1 ((ρ.push x).push r)
  obtain_dep ⟨h,fh,law⟩ := ZFC.uniformize_formula_l pairs Z φ ρ (X := A) (Y := P) (by
    intro x hx
    obtain_dep ⟨g,row⟩ := charge_row Z ff charges hx
    obtain_dep ⟨r,mr⟩ := mean_exists Z hw tr row.1
    exact ⟨r,(space _).mpr mr.1,(read x r).mpr ⟨g,row,mr⟩⟩)
  exact ⟨P,h,space,fh,fun x r xr => (read _ _).mp (law _ _ xr)⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation

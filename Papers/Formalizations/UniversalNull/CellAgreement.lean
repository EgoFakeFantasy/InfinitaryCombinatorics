import Formalizations.UniversalNull.CellTruth
import Formalizations.UniversalNull.ForcedChargeOrder

/-! Transport a masked truth test along an injective Boolean map preserving the two named charges. -/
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
open Samples Samples.Pricing Birth BooleanZF Forest Insertion Support
variable (od : Cond_order_d M D V D) (hb : M.mem b D) (top : ∀ p, M.mem p D → ent p b V)
    (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (alg : Cba_d pairs A R z) (big : Cba_d pairs B S o)
    (hom : Cbh_d pairs A R z B S o h)
    (nt : NamedCharge_d M w D V b A R z t)
    (nu : NamedCharge_d M w D V b B S o u)
    (agree : NamedAgreement_d M D V b t h u)

include hw od hb top onto alg big hom nt nu agree in
theoremₛ move_cell (mono : M.IsSetInjectionFromTo pairs h A B)
    (truth : CellTruth_d pairs D V b A R t a I K) (ac : ent a c h)
    (read : ∀ i y, ent i y J → ∃ x, ent i x I ∧ ent x y h) :
    CellTruth_d pairs D V b B S u c J K := by
  have inc : Inclusion_d pairs A R z B S o h :=
    ⟨mono,hom.zero,fun _ _ _ _ x y =>
      hom.toBh_d.mono_l pairs alg.toBoolean_d big.toBoolean_d x y,hom.neg⟩
  intro i y r iy ir d meet p hp hit
  obtain_dep ⟨x,ix,xy⟩ := read i y iy
  obtain_dep ⟨l,m⟩ := alg.meet _ _ (hom.function.input_mem_of_pairMember xy)
    (hom.function.input_mem_of_pairMember ac)
  obtain_dep ⟨s,_,ls⟩ := hom.function.2.2 _ m.1
  obtain rfl := meet.unique_l pairs big.order (hom.meet _ _ _ _ _ _ xy ac ls m)
  exact truth i x r ix ir l m p hp ((agreement_at Z hw od hb top inc nt enum onto nu agree hp ls).mpr hit)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation

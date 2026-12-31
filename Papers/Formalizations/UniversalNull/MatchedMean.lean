import Formalizations.UniversalNull.MarkAgreement
import Formalizations.UniversalNull.SwitchedVotes
import Formalizations.UniversalNull.SwitchedReading

/-! A common mask may be tested on a projected panel. The corresponding mean is unchanged. -/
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
open Forest Insertion Samples.Disintegration

variable (reg : Forest.Regular_d M D R B S z)
    (tab : Pricing.Table_d M w A B T) (hx : M.mem x A)
    (sw : SwitchedTable_d pairs w A B S z W T T₀)
    (ag : MarkAgreement_d M w T x Q y) (pan : Panel_d pairs B S z J F)
    (tr : Trials_d pairs w J I H) (ultra : FilterZF.Maximal_d (ℳ := M) I H)
    (col : Column_d pairs w J F T₀ x f) (cf : Column_d pairs w J F Q y g)
    (cut : CutProfile_d pairs w J G g a h)
    (pass : ∀ j, M.mem j J → (Samples.Vote_d M G a j ↔ Samples.Vote_d M F W j))
    (ms : Mean_d pairs w H f r) (mt : Mean_d pairs w H h s)

include hw reg tab hx sw ag pan tr ultra col cf cut pass ms mt in
theoremₛ matched_mean : ValueEq_d M r s := by
  apply mean_eq Z hw tr ultra col.1 cut.1 ms mt
  intro j hj
  obtain_dep ⟨P,_,jp⟩ := pan.choose_spec.2.1.2.2 _ hj
  have st := pan.choose_spec.2.2 _ _ jp
  have val := reading_at Z col hj jp
  have spec := cut.2 _ hj _ (voter_entry Z cut.1 hj)
  have test := (pass _ hj).trans (vote_at Z pan jp W)
  by_cases yes : M.mem W P
  · exact agrees_reading Z reg ag st (reading_on_mask Z tab hx sw st val yes)
      (cf.2 _ hj _ _ jp (spec.1 (test.mpr yes)))
  have no := spec.2 (fun v => yes (test.mp v))
  have hr := voter_real Z cut.1 hj
  apply from_near val.1 hr (0 : Mesh Z hw)
  intro n
  have eq : digit hr n = 0 :=
    Mesh.ext (Z.1.eq_of_same_members _ _ fun i =>
      iff_of_false (fun hi => no ⟨_,_,digit_entry hr n,i,hi⟩) (Mesh.empty i))
  rw [reading_off_mask Z hw tab hx sw st val yes n,eq]
  exact Near.refl _

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation

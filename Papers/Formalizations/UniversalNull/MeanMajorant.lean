import Formalizations.UniversalNull.ConcentratedMean
import Formalizations.UniversalNull.CheckedBand
import Formalizations.UniversalNull.ChargeKernel
import Formalizations.UniversalNull.DominatedHit

/-! The exceptional set may depend on the precision. The charge on that set need only be zero, with no countable additivity assumption. -/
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
variable {α₀ β₀ γ₀ β₁ α₁ τ₀ τ₁ χ φ Ω : M.Domain}
open Forest Insertion Samples.Disintegration RandomInput
variable (ba : Boolean_d pairs B S z) (ch : Charge_d pairs w B S z σ)
    (tr : Trials_d pairs w J I H) (ultra : FilterZF.Maximal_d (ℳ := M) I H)

include hw ba ch in
theoremₛ full_off_null (hx : M.mem x B) (zero : ¬ ChargeHit_d M σ x) (ny : Imp_d pairs B S x z y)
    (ys : ent y s σ) (n : Mesh Z hw) : n ≤ digit (ch.2.1 _ _ ys).1 n + 1 := by
  obtain_dep ⟨t,neg⟩ := ba.imp _ _ ba.bot_mem ba.bot_mem
  have top : ∀ q, M.mem q B → ent q t S := fun q h =>
    (neg.2 _ h).mpr (fun _ m => (meet_bounds_d pairs ba.order m).2)
  obtain_dep ⟨v,yv⟩ := ba.imp _ _ ny.1 ba.bot_mem
  have eq := ba.double_neg _ _ _ hx ny yv
  subst v
  obtain ⟨dis,join⟩ := divide_event Z hw ba neg.1 ny.1 yv
    (meet_comm_d pairs (meet_of_le_l pairs ba.order ny.1 neg.1 (top _ ny.1)))
    (meet_comm_d pairs (meet_of_le_l pairs ba.order hx neg.1 (top _ hx)))
  obtain_dep ⟨r,_,xr⟩ := ch.1.choose_spec.2.2.2 _ hx
  obtain_dep ⟨u,_,tu⟩ := ch.1.choose_spec.2.2.2 _ neg.1
  have hu := (ch.2.1 _ _ tu).1
  have le := Laws.add_null Z hw (ch.2.1 _ _ ys).1 (ch.2.1 _ _ xr).1 hu
    (ch.2.2 _ _ _ _ _ _ ys xr tu dis join) (fun hit => zero ⟨r,xr,hit⟩)
  have eq : digit hu n = n := Mesh.ext ((ch.2.1 _ _ tu).2.2 top _ _ (digit_entry hu n))
  exact le_trans eq.ge ((value_le hu (ch.2.1 _ _ ys).1).mp le n)

include hw tr ultra in
theoremₛ mean_majorant (pf : Profile_d pairs w J f) (mr : Mean_d pairs w H f r)
    (hs : UnitReal_d pairs w s) (c : Mesh Z hw)
    (bound : ∀ n : Mesh Z hw, ∃ U u v, Samples.Limit_d pairs w H F U v ∧ ValueLE_d M u v ∧
       ∃ hu : UnitReal_d pairs w u, n ≤ digit hu n + 1 ∧ ∀ j, ∀ hj : M.mem j J,
         Samples.Vote_d M F U j → term Z pf n hj ≤ digit hs n + c) :
    ValueLE_d M r s := by
  obtainₛ P,space := ⟪w ⟶ w⟫ using pairs
  obtainₛ g,ff,rd := ⟪j ∈ J ↦ t ∈ P | t = s⟫ using pairs
  case bound => exact fun _ _ _ h => h.symm ▸ (space _).mpr hs.1
  have const : ∀ j, M.mem j J → ent j s g := fun j hj => (rd _ _).mpr ⟨hj,rfl⟩
  have pg : Profile_d pairs w J g := fun j hj =>
    ⟨s,const _ hj,hs,fun _ h => ff.1.2 _ _ _ h (const _ hj)⟩
  obtain_dep ⟨t,mt⟩ := mean_exists Z hw tr pg
  have eq := mean_constant Z hw tr ultra pg mt hs const
  have ht := mean_real Z hw tr pg mt
  apply from_error (mean_real Z hw tr pf mr) hs (1+(c+(1+1)+(1+1)+1))
  intro n
  obtain_dep ⟨U,u,v,uv,le,hu,large,on'⟩ := bound n
  rw [← add_assoc]
  refine le_trans (concentrated_mean Z hw tr ultra pf pg mr mt uv hu le n c large ?_)
    (add_le_add_left ((value_le ht hs).mp eq.1 n) _)
  intro j hj hit
  have same : term Z pg n hj = digit hs n := Mesh.ext (digit_at (n := n) (voter_real Z pg hj)
    ((ff.1.2 _ _ _ (const _ hj) (voter_entry Z pg hj)) ▸ digit_entry hs n))
  rw [same]
  exact on' _ hj hit

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation

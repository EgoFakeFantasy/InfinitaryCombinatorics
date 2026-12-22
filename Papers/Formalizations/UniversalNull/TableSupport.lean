import Formalizations.UniversalNull.PriceExtension
import Formalizations.UniversalNull.NamedCharge

/-! The integral is positive precisely when a nonzero digit occurs on a nonzero Boolean event. -/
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
variable (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (od : Cond_order_d M D V D) (reg : Regular_d M D V B S z)
    (alg : BooleanZF.Cba_d pairs B S z) (tab : Table_d M w A B T)
    (real : Realizations Z D V w A R o L T)
    (panel : Panel_d pairs B S z J F) (tr : Trials_d pairs w J I H)
    (ultra : FilterZF.Maximal_d (ℳ := M) I H)
    (pos : Positive_d pairs w B z H F)

variable (M : Structure.{u}) in
set_predicate DigitMarked_d / digitMarked_m (w T z x) in M :=
  ⟪∃ n ∈ w, ∃ k ∈ w, (∃ i, i ∈ k) ∧ ∃ Y, mark_sat_l(T,x,n,k,Y) ∧ ¬ Formula.satisfies_extensionalEq_iff_eq(Y,z)⟫

include hw panel tr in
theoremₛ mark_of_price (col : Column_d pairs w J F T x f) (mr : Mean_d pairs w H f r)
    (nz : NonzeroValue_d M r) : DigitMarked_d M w T z x := by
  obtain_dep ⟨n,k,nk,i,ik⟩ := nz
  apply Classical.byContradiction
  intro no
  refine mean_zero Z hw tr col.1 mr ?_ nk i ik
  intro j hj m
  obtain_dep ⟨_,_,ff,states⟩ := panel
  obtain_dep ⟨U,_,ju⟩ := ff.2.2 _ hj
  have read := reading_at Z col hj ju
  let d := digit read.1 m
  obtain_dep ⟨Y,yu,mark⟩ := (read.2 _ m.mem _ d.mem).mp (digit_entry read.1 m)
  have yn : Y ≠ z := fun eq => (states _ _ ju).1.2.1 (eq ▸ yu)
  apply mesh_zero Z
  intro a ha
  exact no ⟨m.val,m.mem,d.val,d.mem,⟨a,ha⟩,Y,mark,yn⟩

include hw onto od reg alg tab real in
theoremₛ table_support (pr : Probability_d pairs w B S z g) :
    ∃ f, Charge_d pairs w A R o f ∧ ∀ x, M.mem x A →
      (ChargeHit_d M f x ↔ DigitMarked_d M w T z x) := by
  obtain_dep ⟨J,I,H,F,_,panel,tr,ultra,pos,_⟩ := representation_in_model Z
    w B S z g hw ((boolean_iff Z).mpr alg.toBoolean_d) pr
  obtain_dep ⟨f,ch,read⟩ := table_charge Z enum onto od hw reg alg tab real panel tr ultra
  refine ⟨f,ch,?_⟩
  intro x hx
  constructor
  · rintro ⟨r,xr,nz⟩
    obtain_dep ⟨u,col,mr⟩ := read _ _ xr
    exact mark_of_price Z hw panel tr col mr nz
  intro mark
  obtain_dep ⟨_,_,ff⟩ := ch.1
  obtain_dep ⟨r,_,xr⟩ := ff.2.2 _ hx
  obtain_dep ⟨u,col,mr⟩ := read _ _ xr
  exact ⟨r,xr,price_at_mark Z hw tab hx tr pos mark col mr⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation

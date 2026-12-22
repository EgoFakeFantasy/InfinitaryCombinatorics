import Formalizations.UniversalNull.FiniteRequirements
import Formalizations.UniversalNull.ClosedCores

/-! Outside a null set a section missing finitely many closed trees misses them at a common level. Finiteness is internal to the model. -/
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
open RandomInput Prefix
local_alias "nul" => Null_d pairs w P
local_alias "ball" => fun x T => InTree_d M w T x

variable (I₀ : kpair_convention_l.Interpretation M) in
set_predicate MissedTrees_d / missedTrees_m (w P s J) in M using I₀ :=
  ⟪∃ X, CantorMass.null_sat_l(w,P,X) ∧ ∀ x ∈ s, x ∉ X →
      ∃ n ∈ w, ∀ T ∈ J, ∀ y ∈ T, ¬ CantorMass.agree_sat_l(n,x,y)⟫

include hw py in
theoremₛ null_either (a : nul A) (b : nul B)
    (ab : ∀ x, M.mem x X ↔ M.mem x A ∨ M.mem x B) : nul X := by
  refine ⟨fun x h => ((ab _).mp h).elim (a.1 x) (b.1 x),?_⟩
  intro i hi
  obtain_dep ⟨j,sj,hj⟩ := hw.1.2 _ hi
  obtain_dep ⟨U,ou,lu,cu⟩ := a.2 _ hj
  obtain_dep ⟨V,ov,lv,cv⟩ := b.2 _ hj
  obtain_dep ⟨W,err,un⟩ := error_add Z hw py hj sj.predecessor_mem ⟨ou,lu⟩ ⟨ov,lv⟩
  exact ⟨W,err.1,err.2,fun x h => (un _).mpr (((ab _).mp h).imp (cu x) (cv x))⟩

include hw py in
theoremₛ missed_trees (fj : fin J)
    (avoid : ∀ T, M.mem T J → ∃ X, nul X ∧ ∀ x, M.mem x s → ball x T → M.mem x X) :
    MissedTrees_d pairs w P s J := by
  obtainₛ Q,pq := ⟪𝒫(J)⟫
  obtainₛ H,rule := ⟪I ∈ Q | missedTrees_sat_l(w,P,s,I)⟫ using pairs
  refine finite_requirements Z hw fj pq rule ?_ ?_
  · intro I empty
    obtain_dep ⟨o,eo,ho⟩ := hw.1.1
    have no := CantorMass.singleton Z hw py ((py w).mpr (fun _ h => h))
      (X := o) (fun x h => (eo _ h).elim)
    exact ⟨o,no,fun _ _ _ => ⟨o,ho,fun _ h => (empty _ h).elim⟩⟩
  rintro I T L _ tj ⟨A,na,out⟩ ins
  obtain_dep ⟨B,nb,hit⟩ := avoid _ tj
  obtainₛ X,un := ⟪A ∪ B⟫
  refine ⟨X,null_either Z hw py na nb un,?_⟩
  intro x hx ox
  obtain_dep ⟨n,hn,no⟩ := out x hx (fun xa => ox ((un _).mpr (.inl xa)))
  have diff : ∃ m, M.mem m w ∧ ∀ y, M.mem y T → ¬ Agree_d M m x y := by
    apply Classical.byContradiction
    intro miss
    refine ox ((un _).mpr (.inr (hit x hx ?_)))
    intro m hm
    exact Classical.byContradiction fun h => miss ⟨m,hm,fun y hy eq => h ⟨y,hy,eq⟩⟩
  obtain_dep ⟨m,hm,fresh⟩ := diff
  obtain_dep ⟨k,hk,nk,mk⟩ := join_nat Z hw hn hm
  refine ⟨k,hk,?_⟩
  intro U hu y hy eq
  rcases (ins _).mp hu with ui|rfl
  · exact no _ ui y hy (trim nk eq)
  exact fresh y hy (trim mk eq)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation

import Formalizations.UniversalNull.FastTransport
import Formalizations.UniversalNull.FastPreservation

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
open Support Insertion Compression
variable (alg : BooleanZF.Cba_d pairs A R z) (act : Action_d pairs A R G U)
    (top : ∀ x, M.mem x f ↔ M.mem x A ∧ x ≠ z) (fixed : M.MemberSubset Y U)
    (old : Old_d pairs A R z B)
    (stable : ∀ x, M.mem x B → ∀ y, Moves_d pairs G x y → M.mem y B)
    (prev : ∀ x, M.mem x E ↔ M.mem x B ∧ x ≠ z)
    (lower : ∀ x, M.mem x B → M.mem x U → x ≠ z → M.mem x X)
    (speed : KeepsFast_d M w d T W E R X F)
    (extendsF : ∀ x y, M.mem x d → M.mem y E → ent x y F → ent x y H)

include top old stable prev lower speed extendsF in
theoremₛ fast_source_map (sent : SentAnswers_d M d f H C K)
    (fast : Fast_d M w d d W T C) : FastSource_d pairs w A R z G U f K B E X := by
  obtain_dep ⟨J,send⟩ := send_answers Z d E F C
  refine ⟨old,stable,prev,lower,fast_enlarge (speed C J send fast) ?_⟩
  rintro n i p _ ⟨q,hq,pq,ans⟩
  obtain_dep ⟨x,hx,xq,a⟩ := (send _ hq _ _).mp ans
  obtain ⟨qb,nq⟩ := (prev _).mp hq
  have qf := (top q).mpr ⟨old.1 _ qb,nq⟩
  exact ⟨q,qf,pq,(sent _ qf _ _).mpr ⟨x,hx,extendsF _ _ hx hq xq,a⟩⟩

include hw alg act top fixed in
theoremₛ limit_speed
    (dense : ∀ p, M.mem p f → ∃ B E X F,
      Old_d pairs A R z B ∧ (∀ x, M.mem x B → ∀ y, Moves_d pairs G x y → M.mem y B) ∧
      (∀ x, M.mem x E ↔ M.mem x B ∧ x ≠ z) ∧
      (∀ x, M.mem x B → M.mem x U → x ≠ z → M.mem x X) ∧
      KeepsFast_d M w d T W E R X F ∧
      (∀ x y, M.mem x d → M.mem y E → ent x y F → ent x y H) ∧
      ∃ q, M.mem q E ∧ ent q p R) :
    KeepsFast_d M w d T W f R Y H := by
  intro C K sent fast
  apply fast_limit Z hw alg act (fun _ h => ((top _).mp h).1) top fixed
  intro p hp
  obtain_dep ⟨B,E,X,F,old,stable,prev,lower,speed,ext,below⟩ := dense _ hp
  exact ⟨B,E,X,fast_source_map Z top old stable prev lower speed ext sent fast,below⟩

include hw alg act top fixed old stable prev lower speed in
theoremₛ rectangle_speed
    (rect : ∀ p, M.mem p f → ∃ q, M.mem q B ∧ ∃ v, M.mem v U ∧ ∃ m,
      BooleanZF.Meet_d pairs A R q v m ∧ m ≠ z ∧ ent m p R) :
    KeepsFast_d M w d T W f R Y F := by
  intro C K sent fast
  have src := fast_source_map Z top old stable prev lower speed (fun _ _ _ _ h => h) sent fast
  exact fast_preservation Z w A R z G U f K f Y hw alg act
    (fun _ h => ((top _).mp h).1) top fixed (fun _ hp => ⟨B,E,X,src,rect _ hp⟩)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation

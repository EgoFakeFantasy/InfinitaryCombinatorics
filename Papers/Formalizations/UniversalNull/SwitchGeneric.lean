import Formalizations.UniversalNull.SwitchedMarks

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
variable (alg : Cba_d pairs B S z) (tab : Pricing.Table_d M w A B T) (wb : M.mem W B)
    (hx : M.mem x A) (st : State_d pairs B S z U)
variable (reg : Forest.Regular_d M D R B S z) (xb : M.mem X B)
    {Γ : M.Domain → Prop} (gs : Generic_d M D R D Γ)
    (sw : SwitchedMark_d pairs B S z W k X Y)
local_alias "seen" => fun Z => ∃ p, Γ p ∧ M.mem p Z

include hw alg wb reg xb gs sw in
theoremₛ switch_generic (hy : seen Y) :
    ((seen W) → seen X) ∧ (¬ (seen W) → ∀ i, ¬ M.mem i k) := by
  obtain ⟨p,gp,py⟩ := hy
  constructor
  · rintro ⟨q,gq,qw⟩
    obtain_dep ⟨r,gr,rp,rq⟩ := gs.directed _ _ gp gq
    have hr := gs.proper _ gr
    obtain_dep ⟨d,m⟩ := alg.meet Y W sw.1 wb
    have le : ent d X S := by
      apply states_test Z hw alg.toBoolean_d m.1 xb
      intro U st du
      obtain ⟨yu,wu⟩ := (st.2.2.1 _ sw.1 _ wb _ m).mp du
      exact ((sw.2 _ st).1 wu).mp yu
    refine ⟨r,gr,((reg.2.2 _ _).mp le).2.2 r ?_⟩
    exact (ropen_meet_values_l zf reg.1 reg.2.2 alg.toBoolean_d sw.1 wb m r).mpr
      ⟨((reg.1 _).mp sw.1).2.1 _ _ (gs.proper _ gp).1 ⟨hr.1,hr.2,rp⟩ py,
       ((reg.1 _).mp wb).2.1 _ _ (gs.proper _ gq).1 ⟨hr.1,hr.2,rq⟩ qw⟩
  intro no i ik
  have le : ent Y W S := by
    apply states_test Z hw alg.toBoolean_d sw.1 wb
    intro U st yu
    exact Classical.byContradiction (fun h => ((sw.2 _ st).2 h).mp yu i ik)
  exact no ⟨p,gp,((reg.2.2 _ _).mp le).2.2 p py⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation

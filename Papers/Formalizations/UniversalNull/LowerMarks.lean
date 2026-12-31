import Formalizations.UniversalNull.LiveCut
import Formalizations.UniversalNull.EvaluationPoints
import Formalizations.UniversalNull.MatchedSlots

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
open Forest Insertion
variable (od : Cond_order_d M D V D) (oc : Cond_order_d M C S C)
    (pr : Projection_d pairs C S D V f)
    {Ω : M.Domain → Prop} (gen : Generic_d M D V D Ω)
open Samples Samples.Pricing
variable (hb : M.mem b D) (top : ∀ p, M.mem p D → ent p b V)
local_alias "atD" => extension_l M zf D V D
local_alias "interp" => fun {N₁ : Structure.{u}} (zz : N₁.Models ZFC) =>
  kpair_interpretation_l N₁ zz.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l zz)))
local_alias "valD" => Qval_d M D V D
local_alias "ezD" => preserves_zfc_l od Z
local_alias "chkD" => fun Ω (e : M.Domain → (atD Ω).Domain) =>
  ∀ x s, Check_d M b x s → Qval_d M D V D Ω s (e x)
open RandomInput
variable (e : M.Domain → (atD Ω).Domain) (chk : chkD Ω e)
    (inj : Function.Injective e) (full : ∀ x y, (atD Ω).mem y (e x) ↔ ∃ p, M.mem p x ∧ e p = y)
    {U' S' A' T' : (atD Ω).Domain}
    (src : ∀ y, (atD Ω).mem y U' ↔ ∃ u, M.mem u C ∧ Accepted M f Ω u ∧ e u = y)
    (rs : Restricted_d (atD Ω) U' (e S) S')
    (step : Two_step_d M D V D b A T W C S)
    (coord : ∀ x p, ent x p f ↔ M.mem x C ∧ ∃ s, KPair_d M x p s)
    (va : valD Ω A A') (vt : valD Ω T T') (ot : Cond_order_d (atD Ω) A' T' A')
local_alias "nen" => Entry_d (atD Ω)
variable {Λ : M.Domain}
    (names : FactorNames_d M D V A T t)
    (ck : Check_d M b w k)
    (gb : Ω b)

include hw py od oc gen top chk inj full src rs step coord names ck in
theoremₛ lower_marks (marks : MatchedSlots_d M w P D V b A t k C E R d F r l X Λ) :
    ∃ P' N' O' B' R' z' a' k',
      RandomInput.Full_d (interp (ezD gen)) (e w) P' N' O' ∧
      Regular_d (atD Ω) N' O' B' R' z' ∧ BooleanZF.Cba_d (interp (ezD gen)) B' R' z' ∧
      (∀ i, (atD Ω).mem i a' ↔ (atD Ω).mem i B' ∧ i ≠ z') ∧
      PointMap_d (interp (ezD gen)) U' S' a' R' N' k' ∧
      MarksBelow e w P E R d F r l X Λ P' N' O' k' := by
  obtain_dep ⟨p,gp⟩ := gen.inhabited
  have gb := gen.upward _ _ gp step.base (top _ (gen.proper _ gp).1)
  obtain_dep ⟨A₀,va₀⟩ := name_value_l (R := V) (z := D) (U := Ω) names.1
  obtain_dep ⟨T₀,vt₀⟩ := name_value_l (R := V) (z := D) (U := Ω) names.2.1
  obtain_dep ⟨P₀,vp₀⟩ := name_value_l (R := V) (z := D) (U := Ω) names.2.2.1
  have rand := Prefix.read_full_random Z od gen e hw py names inj full step.base gb va₀ vt₀ vp₀
  have ez := ezD gen
  obtain_dep ⟨B',R',z',fam,empty,ord,alg⟩ := ropen_completion_l (ZFC.models_zf_l ez) rand.2.2.1
  have ro : Regular_d (atD Ω) A₀ T₀ B' R' z' := ⟨fam,empty,ord⟩
  obtain_dep ⟨a',_,pos⟩ := positive_part ez B' R' z'
  obtain_dep ⟨k',low,points⟩ := evaluation_points Z od oc gen top e chk inj full src rs step
    coord va₀ vt₀ rand.2.2.1 rand.2.1.2.1 rand.2.2.2.2 ro alg pos.1
  refine ⟨P₀,A₀,T₀,B',R',z',a',k',rand,ro,alg,pos.1,low,
    matched_below Z od gen e chk inj full step names ck gb vp₀ marks points ?_⟩
  intro u i s hu gi us
  have live := (src _).mpr ⟨u,hu,⟨i,(coord _ _).mpr ⟨hu,s,us⟩,gi⟩,rfl⟩
  exact (low.1.2.2 _ live).imp fun _ h => h.2

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation

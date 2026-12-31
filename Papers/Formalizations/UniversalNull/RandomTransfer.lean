import Formalizations.UniversalNull.PositiveRectangle
import Formalizations.UniversalNull.StateDisintegration

/-! Disintegrate the rectangle charge over the old random forcing. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.RandomInput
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
open InfinitaryCombinatorics.Formalizations.UniversalNull.Samples
open Mesh Birth
open Samples.Disintegration
open YesMetaZFC.SetTheory.Internal
open Forest Insertion Samples.Pricing
variable (ord : Cond_order_d M B R B) (step : Two_step_d M B R B b A T W C S)
    (big : Cond_order_d M C S C) (reg : Forest.Regular_d M C S D V z)
    (alg : BooleanZF.Cba_d pairs D V z)
    (pr : Projection_d pairs C S B R f)
    (coord : ∀ x p, ent x p f ↔ M.mem x C ∧ ∃ s, KPair_d M x p s)
    (base : Forest.Regular_d M B R K H z) (emb : Embedding_d pairs C f K H z D V F E)
variable (hw : M.IsOmega w) (py : pow P w) (names : FactorNames_d M B R A T t)
    (book : ClosedBook_d M w P L)
    (rand : Full_d pairs w P N O) (old : Forest.Regular_d M N O I J z)
    (ck : Check_d M b w k) (cl : Check_d M b L l)
variable (tab : CoreTable_d pairs w P N I B R b k t l C G)
    (ff : fn h I D)
    (map : ∀ a Y, ent a Y h ↔ M.mem a I ∧ EventClosure_d M C S G a Y)
variable (ground : BooleanZF.Cba_d pairs I J z) (data : CellPrice_d pairs w P N I J z g)
variable (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (top : ∀ p, M.mem p B → ent p b R) (src : BooleanZF.Cba_d pairs K H z)
    {σ τ : M.Domain}

variable (I₀ : kpair_convention_l.Interpretation M) in
set_predicate RandomTransfer_d / randomTransfer_m (w N O P I J z D V F h g σ) in M using I₀ :=
  ⟪BooleanZF.cbh_sat_l(I,J,z,D,V,z,h) ∧
    (∀ a c x, entry_sat_l(a,x,h) → entry_sat_l(c,x,h) → Formula.satisfies_extensionalEq_iff_eq(a,c)) ∧
    positiveRect_sat_l(D,V,z,F,h) ∧
    (∃ u, probability_sat_l(w,D,V,z,u) ∧ marginal_sat_l(F,σ,u) ∧ marginal_sat_l(h,g,u) ∧
      rectangleLaw_sat_l(w,D,V,F,h,g,u)) ∧
    ∃ Q, firstGraph_sat_l(F,σ,Q) ∧ forcesCoupled_sat_l(N,O,P,w,I,D,V,z,h,Q)⟫

include ord step big reg alg pr coord base emb hw py names book rand old ck cl tab ff map
  ground data onto top src in
theoremₛ random_transfer (ps : Probability_d pairs w K H z σ) :
    RandomTransfer_d pairs w N O P I J z D V F h g σ := by
  obtain ⟨u,pu,first,second,law⟩ := rectangle_probability Z ord step big reg alg pr coord base emb
    hw py names book rand old ck cl tab ff map ground data enum onto top src ps
  have hom := charged_complete Z hw ground alg data.1 pu ff
    (fun _ _ _ _ => core_mono Z ord step big reg hw py names book rand old ck cl tab ff map enum onto)
    (fun _ _ _ _ => core_disjoint Z ord step big reg alg hw py names book rand old ck cl tab
      ff map ground enum onto) second data.2.1
  have inj : ∀ a c x, ent a x h → ent c x h → a = c := fun _ _ _ =>
    charged_injective Z hw ground alg data.1 pu second hom.toBh_d
  obtain ⟨Q,req⟩ := first_graph Z emb ps
  refine ⟨hom,inj,positive_rect Z alg emb hw ff data pu law,⟨u,pu,first,second,law⟩,Q,req,?_⟩
  exact state_disintegration Z enum onto w N O P I J z D V z h g u Q hw rand.2.2.1
    rand.2.1.2.1 rand.2.2.2.2 old ground alg hom inj data.1 data.2.1 pu second
    (fun _ _ => reverse_factor Z emb hw data ps pu first second law req)

end InfinitaryCombinatorics.Formalizations.UniversalNull.RandomInput

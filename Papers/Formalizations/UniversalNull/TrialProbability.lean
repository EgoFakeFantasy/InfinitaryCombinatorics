import Formalizations.UniversalNull.CopyLimits
import Formalizations.UniversalNull.DenseState

/-! A single ultrafilter on the conditional trials computes the price of
every quotient class. Its trace suffices to compare with prescribed values. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.Samples
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport InfinitaryCombinatorics.CountableSupport.CantorMass
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "ent" => Entry_d M
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)
local_alias "fn" => M.IsSetFunctionFromTo pairs
variable {w P X T R b D V k l m n i j p q r f g h x y a c d s t : M.Domain}
variable {I U J F G H K A S z B E Y W L Q : M.Domain}
open Birth
variable {C O N v u o : M.Domain}
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "fin" => Finite_d pairs w
local_alias "prod" => M.IsCartesianProduct pairs
variable {a₀ a₁ c₀ c₁ j₀ j₁ t₀ t₁ f₀ f₁ D₀ D₁ d₀ d₁ X₀ X₁ Y₀ Y₁ u₀ u₁ r₀ r₁ : M.Domain}
open Mesh
open Average Forest
namespace Disintegration
open Pricing
variable {k₀ k₁ m₀ m₁ n₀ n₁ p₀ p₁ b₀ b₁ e₀ e₁ x₀ x₁ y₀ y₁ v₀ v₁ g₀ g₁ : M.Domain}
variable {Z₀ M₀ N₀ B₀ T₀ R₀ W₀ W₁ w₀ w₁ β γ δ σ τ : M.Domain}

variable {Γ : M.Domain} (hw : M.IsOmega w) (alg : Birth.Algebra_d pairs A R o)
    (base : Base_d M A R o G) (locus : Locus_d pairs A R o U Q)
    (quot : Quotient_d M A R o B L Γ Q) (trace : TraceBase_d M B L Γ G)
    (res : Restricted_d M Q R V) (reg : Regular_d M Q V C S z)
    (big : BooleanZF.Cba_d pairs C S z) (ff : fn f A C)
    (graph : ∀ x X, ent x X f ↔ M.mem x A ∧ Class_d M U Q x X)
    (pan : Panel_d pairs A R o J F) (all : Copies_d pairs w C S z K P)
variable (tr : Trials_d pairs w J I H) (focus : Focus_d M F R G H)
    (space : TrialSpace_d pairs w K N)

include hw alg base locus quot trace res reg big ff graph pan tr focus in
theoremₛ trial_probability
    (freq : ∀ x, M.mem x Q → ∃ n, M.mem n w ∧ Frequent_d pairs H F n x) :
    ∃ H₁ g, FilterZF.Maximal_d (ℳ := M) I H₁ ∧ M.MemberSubset H H₁ ∧
      Probability_d pairs w C S z g ∧
      ∀ x X r, ent x X f → ent X r g → Limit_d pairs w H₁ F x r := by
  obtain ⟨H₁,ultra,sub⟩ := FilterZF.uf_extend_l Z hw tr.2.1 tr.2.2
  have tr₁ : Trials_d pairs w J I H₁ := ⟨tr.1,ultra.1,ultra.2.1⟩
  have foc : Focus_d M F R G H₁ := by
    intro a ag
    obtain ⟨W,wh,yes⟩ := focus a ag
    exact ⟨W,sub W wh,yes⟩
  obtain ⟨K,P,cop⟩ := copies Z w C S z
  obtainₛ N,space := ⟪T ∈ 𝒫(K) | finite_sat_l(w,T) ∧ ∃ j, j ∈ T⟫ using pairs
  obtain ⟨O,tr',cut⟩ := class_filter Z hw (K := K) (N := N) space tr₁
    (fun E fe => simultaneous Z hw alg base locus quot trace res reg big ff graph
      pan cop tr₁ foc space fe)
  have pos := carry_positive Z hw tr₁ tr' cut locus res reg ff graph cop.1 (by
    intro x xq
    obtain ⟨n,hn,W,wh,yes⟩ := freq x xq
    exact ⟨n,hn,W,sub W wh,yes⟩)
  obtain ⟨O₁,g,maxO,inc,prob,lim⟩ := averaging_in_model Z w C S z K N O P
    hw (finitary Z big) cop.1 tr' pos
  obtain ⟨_,h,_,fh,values⟩ := limits_exist Z hw ultra A F
  refine ⟨H₁,g,ultra,sub,prob,?_⟩
  intro x X r xx xr
  obtain ⟨s,_,xs⟩ := fh.2.2 _ (ff.input_mem_of_pairMember xx)
  have first := values _ _ xs
  have eq := same_limit Z hw tr' maxO (carry_limit Z hw tr₁ tr' cut inc xx first)
    (lim X r xr) (fun _ _ => Iff.rfl)
  exact eq ▸ first

end Disintegration
end InfinitaryCombinatorics.Formalizations.UniversalNull.Samples

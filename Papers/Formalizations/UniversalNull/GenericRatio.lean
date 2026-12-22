import Formalizations.UniversalNull.DenseRatio

/-! An old element compatible with the whole generic satisfies the
lower bound below a member of that generic. -/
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

variable (hw : M.IsOmega w) (src : BooleanZF.Cba_d pairs B S z)
    (dst : BooleanZF.Cba_d pairs A R o) (emb : BooleanZF.Cbh_d pairs B S z A R o L)
    (pan : Panel_d pairs A R o J F) (tr : Trials_d pairs w J I H)
    (ultra : FilterZF.Maximal_d (ℳ := M) I H) (positive : Samples.Positive_d pairs w A o H F)

include hw src dst emb pan tr ultra positive in
theoremₛ generic_lower (exhaust : Exhaust_d pairs w B S z L H F) (hc : M.mem c A)
    {Ω : M.Domain → Prop} (gen : Generic_d M B S z Ω)
    (compat : ∀ X x, Ω X → ent X x L → Cmp_d M A R o c x) :
    ∃ X, Ω X ∧ ∃ n, M.mem n w ∧ Stable_d pairs B S z L H F n c X := by
  obtainₛ E,cut := ⟪X ∈ B | (∃ x, entry_sat_l(X,x,L) ∧ ¬ cmp_sat_l(A,R,o,c,x)) ∨
    ∃ n ∈ w, stable_sat_l(B,S,z,L,H,F,n,c,X)⟫ using pairs
  obtain ⟨W,gw⟩ := gen.inhabited
  obtain ⟨X,gx,xe⟩ := gen.meets W gw E (by
    intro Y yw
    obtain ⟨y,_,yy⟩ := emb.function.2.2 _ yw.1
    by_cases cy : Cmp_d M A R o c y
    · obtain ⟨U,ub,nz,uy,h⟩ := dense_lower Z hw src dst emb pan tr ultra positive exhaust hc yy cy
      exact ⟨U,⟨ub,nz,uy⟩,(cut _).mpr ⟨ub,.inr h⟩⟩
    exact ⟨Y,⟨yw.1,yw.2.1,src.order.refl _ yw.1⟩,(cut _).mpr ⟨yw.1,.inl ⟨y,yy,cy⟩⟩⟩)
  exact ⟨X,gx,((cut X).mp xe).2.resolve_left fun ⟨x,xx,h⟩ => h (compat _ _ gx xx)⟩

end Disintegration
end InfinitaryCombinatorics.Formalizations.UniversalNull.Samples

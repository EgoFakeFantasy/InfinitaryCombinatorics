import Formalizations.UniversalNull.CheckBands
import Formalizations.UniversalNull.TrialMesh
import Formalizations.UniversalNull.ConditionTrials

/-! Any digit of a conditional limit must be seen on a base slice.
This reduces agreement to inequalities on finite trials in the ground. -/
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
open Forest
namespace Disintegration
variable {k₀ k₁ m₀ m₁ n₀ n₁ p₀ p₁ b₀ b₁ e₀ e₁ x₀ x₁ y₀ y₁ v₀ v₁ g₀ g₁ : M.Domain}
variable {Z₀ M₀ N₀ B₀ T₀ R₀ W₀ W₁ w₀ w₁ β γ δ σ τ : M.Domain}

section
variable (K₀ : kpair_convention_l.Interpretation M)
set_predicate Balanced_d / balanced_m (w B z L H F x r) in M using K₀ :=
  ⟪unitReal_sat_l(w,r) ∧ ∀ Y ∈ B, ¬ Formula.satisfies_extensionalEq_iff_eq(Y,z) →
    ∀ y, entry_sat_l(Y,y,L) → ∀ n ∈ w, ∀ k, entry_sat_l(n,k,r) →
      ∃ W ∈ H, ∀ D ∈ W, ∀ T, slice_sat_l(F,y,D,T) → (∃ j, j ∈ T) →
        ∀ X, slice_sat_l(F,x,T,X) → ∀ l ∈ w, band_sat_l(n,l,T,X) →
          upToThree_sat_l(k,l) ∧ upToThree_sat_l(l,k)⟫
end

theoremₛ conditioned_cell_below (ag : M.mem a G)
    (rule : ∀ Y, M.mem Y K ↔ M.MemberSubset Y T ∧ Conditioned_d M F R G H T Y)
    (maxO : FilterZF.Maximal_d (ℳ := M) T O) (sub : M.MemberSubset K O)
    (lim : Limit_d pairs w O F x s) (nl : ent n l s) :
    ∃ y, M.mem y G ∧ ent y a R ∧ ∀ W, M.mem W H → ∃ D, M.mem D W ∧ ∃ U, M.mem U T ∧
      Slice_d M F y D U ∧ CountCell_d pairs F x n l U := by
  classical
  by_contra bad
  obtainₛ Y,cut := ⟪U ∈ T | ¬ countCell_sat_l(F,x,n,l,U)⟫ using pairs
  have yk : M.mem Y K := by
    refine (rule Y).mpr ⟨fun _ h => ((cut _).mp h).1,a,ag,?_⟩
    intro y yg ya
    have no := not_forall.mp (fun h => bad ⟨y,yg,ya,h⟩)
    obtain ⟨W,miss⟩ := no
    have wh : M.mem W H := Classical.byContradiction fun m => miss (fun h => (m h).elim)
    refine ⟨W,wh,?_⟩
    intro D dw U ut slice
    exact (cut _).mpr ⟨ut,fun cell => miss (fun _ => ⟨D,dw,U,ut,slice,cell⟩)⟩
  obtain ⟨V,vo,ok⟩ := lim.2 n l nl
  obtain ⟨U,_,uy,uv⟩ := common_trial maxO (sub _ yk) vo
  exact ((cut U).mp uy).2 (ok U uv)

theoremₛ conditioned_cell (inh : ∃ a, M.mem a G)
    (rule : ∀ Y, M.mem Y K ↔ M.MemberSubset Y T ∧ Conditioned_d M F R G H T Y)
    (maxO : FilterZF.Maximal_d (ℳ := M) T O) (sub : M.MemberSubset K O)
    (lim : Limit_d pairs w O F x s) (nl : ent n l s) :
    ∃ y, M.mem y G ∧ ∀ W, M.mem W H → ∃ D, M.mem D W ∧ ∃ U, M.mem U T ∧
      Slice_d M F y D U ∧ CountCell_d pairs F x n l U := by
  obtain ⟨_,ag⟩ := inh
  obtain ⟨y,yg,_,ok⟩ := conditioned_cell_below Z ag rule maxO sub lim nl
  exact ⟨y,yg,ok⟩

end Disintegration
end InfinitaryCombinatorics.Formalizations.UniversalNull.Samples

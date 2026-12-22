import Formalizations.UniversalNull.MissedTrees
import Formalizations.UniversalNull.TreeCover
import Formalizations.UniversalNull.TupleCenter
import Formalizations.UniversalNull.CoreErrors

/-! Transfer predensity by finite closed refinements, with no chain condition or probability assumption on the prefix. The exceptional open covers are transported by their old cylinder codes. -/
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
variable (random : Full_d pairs w P N O)
    {M' : Structure.{u}} (Z' : M'.Models ZFC) (e : M.Domain → M'.Domain)
    (inj : Function.Injective e) (all : ∀ x y, M'.mem y (e x) ↔ ∃ t, M.mem t x ∧ e t = y)
    (nat : M'.IsOmega (e w)) {P' s' A' T' : M'.Domain} (py' : M'.IsPowerSetOf P' (e w))
local_alias "tar" => kpair_interpretation_l M' Z'.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l Z')))
local_alias "mem" => image_member_l e inj all

include hw py random Z' inj all nat py' in
theoremₛ trees_cover (dense : ∀ s, M.mem s N → ∃ t, Below_d M N O N t s ∧ M.mem t I)
    (down : ∀ s, M.mem s I → ∀ t, Below_d M N O N t s → M.mem t I)
    (sub : M'.MemberSubset s' P')
    (avoid : ∀ T, M.mem T I → Closed_d M w P T →
      ∃ X, Null_d tar (e w) P' X ∧ ∀ x, M'.mem x s' → InTree_d M' (e w) (e T) x → M'.mem x X) :
    Null_d tar (e w) P' s' := by
  refine ⟨sub,?_⟩
  intro i' hi'
  obtain_dep ⟨i,hi,rfl⟩ := (all w _).mp hi'
  obtain_dep ⟨j,sj,hj⟩ := hw.1.2 _ hi
  obtain_dep ⟨U,L,err,fl,li,closed,cov⟩ := tree_cover Z hw py random dense down hj
  obtain_dep ⟨O',cut,eo⟩ := reopen_error Z Z' e inj all hw py nat py' err hj
  have miss : MissedTrees_d tar (e w) P' s' (e L) := by
    apply missed_trees Z' nat py' (checked_finite Z Z' e inj all fl)
    intro T' ht
    obtain_dep ⟨T,tl,rfl⟩ := (all L _).mp ht
    exact avoid T (li _ tl) (closed _ tl)
  obtain_dep ⟨X,nx,out⟩ := miss
  obtain_dep ⟨V,op,light,hit⟩ := nx.2 _ ((mem).mpr hj)
  obtain_dep ⟨W,ew,un⟩ := error_add Z' nat py' ((mem).mpr hj)
    ((mem).mpr sj.predecessor_mem) eo ⟨op,light⟩
  refine ⟨W,ew.1,ew.2,?_⟩
  intro x xs
  apply (un x).mpr
  by_cases xx : M'.mem x X
  · exact .inr (hit x xx)
  obtain_dep ⟨n,hn,far⟩ := out x xs xx
  left
  refine (cut _).mpr ⟨sub _ xs,n,hn,?_⟩
  intro y yp xy
  obtain_dep ⟨a,ap,rfl⟩ := (all P _).mp yp
  apply (mem).mpr
  apply Classical.byContradiction
  intro au
  obtain_dep ⟨T,tl,at'⟩ := cov a ap au
  exact far _ ((mem).mpr tl) _ ((mem).mpr at') xy

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation

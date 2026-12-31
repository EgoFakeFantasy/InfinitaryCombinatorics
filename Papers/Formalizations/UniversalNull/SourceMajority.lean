import Formalizations.UniversalNull.SourceCover
import Formalizations.UniversalNull.SideJoin
import Formalizations.UniversalNull.MajoritySeed

/-! A robust majority must be visible on at least one source cell at every stronger condition. -/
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
open RandomInput BooleanZF
open Prefix
variable {Φ Ψ : M.Domain}
    (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (bs : BooleanStage_d pairs B R)
    (stage : RandomStage_d pairs w P B R b K H z A T t W C S c f D V F E k Ψ Φ)

local_alias "plus" => M.IsOrdinalAddition pairs

include hw py enum onto stage in
theoremₛ retained_majority (kept : Retained_d pairs w P i U d m L)
    (hx : M.mem X D) (strong : Robust_d pairs w P B R b X U d q)
    (hp : M.mem p B) (pq : ent p q R) :
    ∃ c, M.mem c L ∧ ∃ t I, Tile_d M c i m t ∧ Tube_d M P m t I ∧
      HasMajority_d M B R b w X I p := by
  obtain_dep ⟨I,J,H,part,ci,cj,small,fh,cl,apart,un,ne,cells⟩ :=
    kept
  obtain_dep ⟨ord,_,top,_,_,names,_,step,big,_,_,_,_,_,_,reg,_⟩ := stage
  have out := KP.mem_irrefl_d kp w
  apply Classical.byContradiction
  intro no
  have neg : ∀ V, M.mem V H → ForceSide_d M B R b w X V p w := by
    intro V hv
    obtain_dep ⟨c,hc,t,ct,cv⟩ := cells V hv
    exact absent_side ord hp out (fun h => no ⟨c,hc,t,V,ct,cv,h⟩)
  have empty := side_join Z enum onto hw py ord top names step big reg hx hp fh cl apart neg un ne
  exact out ((empty p hp (ord.refl p hp)).mpr (strong p hp pq I J part ci cj small))

include hw py enum onto stage in
theoremₛ source_majority (hn : M.mem n w) (ha : M.mem a P)
    (cyl : Tube_d M P n a U) (nj : M.MemberSubset n j) (hj : M.mem j w)
    (hk : M.mem i K₀) (sel : Selected_d M P K₀ j Y)
    (key : ∀ i' x, ent i' x Y ↔ i' = i ∧ M.mem x U)
    (hs : M.mem s w) (ds : M.mem d s) (add : plus m j s) (jm : M.mem j m)
    (src : Sources_d M K₀ j m Y L) (remn : Remainder_d pairs w P K₀ j m Y L)
    (hx : M.mem X D) (strong : Robust_d pairs w P B R b X U d q)
    (hp : M.mem p B) (pq : ent p q R) :
    ∃ c, M.mem c L ∧ ∃ t I, Tile_d M c i m t ∧ Tube_d M P m t I ∧
      HasMajority_d M B R b w X I p :=
  retained_majority Z hw py enum onto stage
    (source_partition Z hw py hn ha cyl nj hj hk sel key hs ds add jm src remn) hx strong hp pq

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation

import Formalizations.UniversalNull.LocalDensity
import Formalizations.UniversalNull.InputColumns
import Formalizations.UniversalNull.ColumnHom
import Formalizations.UniversalNull.PrefixSampledForest

/-! Use the existing principal-column embedding to read the forest sampling theorem on any random stage. -/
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
open RandomInput BooleanZF
open Prefix
variable {Φ Ψ : M.Domain}
    (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (bs : BooleanStage_d pairs B R)
    (stage : RandomStage_d pairs w P B R b K H z A T t W C S c f D V F E k Ψ Φ)
open Support
variable {S₁ U₁ Γ Γ₁ F₁ G₁ ξ₁ ι π : M.Domain}
    (alg : Cba_d pairs A₁ S₁ z) (pos : PositivePart_d M A₁ S₁ z B R)
    (part : PositivePart_d M D V z I J)

include stage alg pos in
theoremₛ forest_columns :
    ∃ ι, M.IsSetInjectionFromTo pairs ι A₁ D ∧ Cbh_d pairs A₁ S₁ z D V z ι ∧
      ClopenMap_d pairs w P A₁ z D V ι Ψ ∧
      ∀ p x, M.mem p B → ent p x ι → ent p x Φ := by
  have st := stage
  obtain_dep ⟨_,_,_,src,alg₀,_,_,_,_,_,_,_,_,pr,_,reg,_,emb,_,map,_,_,read⟩ := st
  obtain_dep ⟨ι,col⟩ := column_map Z alg pos src pr reg emb
  have hom := column_hom Z alg pos src pr reg alg₀ emb col
  have use p x (hp : M.mem p B) (px : ent p x ι) :=
    principal_input_column Z alg pos stage col hp px
  refine ⟨ι,col.1,hom,⟨map.1,?_⟩,use⟩
  intro U i ui
  obtain_dep ⟨cu,hi,un,live,cover⟩ := map.2 U i ui
  refine ⟨cu,hi,un,?_,cover⟩
  intro ne p hp pz x m px meet
  obtain_dep ⟨_,Q,rp,qx⟩ := (read _ _).mp (use _ _ ((pos.1 _).mpr ⟨hp,pz⟩) px)
  exact live ne Q (emb.1.function.input_mem_of_pairMember qx)
    (fun eq => src.2.1 p (eq ▸ rp.2.1)) x m qx meet

include Z in
theoremₛ select_clopen (hk : M.mem i K₀) (cu : Clopen_d M w P U) (du : Decided_d M P U j) :
    ∃ Y, Selected_d M P K₀ j Y ∧ ∀ k x, ent k x Y ↔ k = i ∧ M.mem x U := by
  obtainₛ Q,un := ⟪K₀ ∪ P⟫
  obtainₛ Y,rel,read := ⟪k,x ∈ Q | k = i ∧ x ∈ U⟫ using pairs
  have rule k x : ent k x Y ↔ k = i ∧ M.mem x U := by
    refine (read k x).trans ⟨fun t => t.2.2,?_⟩
    rintro ⟨rfl,hx⟩
    exact ⟨(un _).mpr (.inl hk),(un _).mpr (.inr (cu.1 _ hx)),rfl,hx⟩
  refine ⟨Y,?_,rule⟩
  intro k _ x hx y hy ag
  rw [rule,rule]
  exact and_congr_right fun _ => ⟨fun t => du x t y hy ag,fun t => du y t x hx (flip ag)⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation

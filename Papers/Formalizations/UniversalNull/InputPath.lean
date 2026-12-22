import Formalizations.UniversalNull.InputRigidity
import Formalizations.UniversalNull.CommonRandom

/-! Paths of complete embeddings transport each old column by the specified section and keep the same clopen input. -/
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
open Samples.Pricing RandomInput
variable {Φ Ψ Λ Φ₁ Ψ₁ Λ₁ Δ y₁ B₁ G₁ H₁ N₁ O₁ : M.Domain}
open BooleanZF
variable {Φ₂ Ψ₂ H₂ O₂ : M.Domain}

variable (I₀ : kpair_convention_l.Interpretation M) in
set_predicate InputPath_d / inputPath_m (H O z Φ Ψ H₁ O₁ o Φ₁ Ψ₁ J F) in M using I₀ :=
  ⟪BooleanZF.cbh_sat_l(H,O,z,H₁,O₁,o,F) ∧
    (∀ i x, entry_sat_l(i,x,Φ) → ∃ v y, entry_sat_l(i,v,J) ∧
      entry_sat_l(v,y,Φ₁) ∧ entry_sat_l(x,y,F)) ∧
    ∀ r x, entry_sat_l(r,x,Ψ) → ∃ y, entry_sat_l(r,y,Ψ₁) ∧ entry_sat_l(x,y,F)⟫

theoremₛ input_path_compose
    (first : InputPath_d pairs H O z Φ Ψ H₁ O₁ o Φ₁ Ψ₁ J F)
    (next : InputPath_d pairs H₁ O₁ o Φ₁ Ψ₁ H₂ O₂ b Φ₂ Ψ₂ K G)
    (comp : Composite_d M J K L) :
    ∃ T, Composite_d M F G T ∧ InputPath_d pairs H O z Φ Ψ H₂ O₂ b Φ₂ Ψ₂ L T := by
  obtain_dep ⟨T,ft,read⟩ := compose_graph Z first.1 next.1
  refine ⟨T,read,compose_complete Z first.1 next.1 read ft,?_,?_⟩
  · intro i x ix
    obtain_dep ⟨j,y,ij,jy,xy⟩ := first.2.1 i x ix
    obtain_dep ⟨k,u,jk,ku,yu⟩ := next.2.1 j y jy
    exact ⟨k,u,(comp _ _).mpr ⟨j,ij,jk⟩,ku,(read _ _).mpr ⟨y,xy,yu⟩⟩
  intro r x rx
  obtain_dep ⟨y,ry,xy⟩ := first.2.2 r x rx
  obtain_dep ⟨u,ru,yu⟩ := next.2.2 r y ry
  exact ⟨u,ru,(read _ _).mpr ⟨y,xy,yu⟩⟩

theoremₛ input_path_of_square
    (one : RandomStage_d pairs w P D V b K B z A T t W C S y f H O G N k Ψ Φ)
    (two : RandomStage_d pairs w P E J c K₁ B₁ z A₁ T₁ t₁ W₁ X R y₁ g H₁ O₁ G₁ N₁ l Ψ₁ Φ₁)
    (sec : Section_d pairs E J D V q L)
    (sq : StableRandom_d pairs w D V b E J q C H O Φ Ψ X H₁ O₁ Φ₁ Ψ₁ z a a₁ F p I) :
    InputPath_d pairs H O z Φ Ψ H₁ O₁ z Φ₁ Ψ₁ L F := by
  obtain_dep ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,cl,fl,_,_⟩ := one
  obtain_dep ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,cl₁,fr,_,_⟩ := two
  obtain_dep ⟨_,_,_,_,_,_,hom,_,_,_,im,_,_,cols,cells⟩ := sq
  refine ⟨hom,?_,?_⟩
  · intro i x ix
    obtain_dep ⟨v,ve,iv⟩ := sec.1.2.2 i (fl.input_mem_of_pairMember ix)
    obtain_dep ⟨y,_,vy⟩ := fr.2.2 _ ve
    exact ⟨v,y,iv,vy,((im _ _).mp (cols L sec _ _ _ _ iv ix vy)).2⟩
  intro r x rx
  obtain_dep ⟨y,_,ry⟩ := cl₁.1 r (cl.2 _ _ rx).1
  exact ⟨y,ry,cells _ _ _ rx ry⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation

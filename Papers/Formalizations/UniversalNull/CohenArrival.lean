import Formalizations.UniversalNull.CohenVertex
import Formalizations.UniversalNull.NullCuts
import Formalizations.UniversalNull.FastArrival
import Formalizations.UniversalNull.ProjectionSpeed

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
open Forest RandomInput Insertion
variable {Φ Ψ Λ Φ' Ψ' Λ' Z₀ Z₁ : M.Domain}
variable (vertex : CohenVertex_d pairs w T K L o A J z X G F E W)
    (old : TaggedTop_d pairs t R K L o Ψ)
    (born : TaggedTop_d pairs e R A J z Φ)
    (into : ShowsBelow_d M R J Φ Ψ F)

include vertex old born into in
theoremₛ read_cohen : BirthCut_d pairs w T t e R E J W Φ := by
  obtain ⟨_,hom,inj,im,_,_,_,_,pos,lower,total,marks⟩ := vertex
  refine ⟨tagged_positives Z born pos,born.2.2.2,?_,total,marks⟩
  intro p hp
  obtain_dep ⟨x,hx,px⟩ := old.1.1.2.2 _ hp
  obtain_dep ⟨y,_,xy⟩ := hom.function.2.2 _ hx
  have ne : y ≠ z := fun eq => old.2.1 _ _ px (inj _ _ _ xy (eq.symm ▸ hom.zero))
  exact ⟨y,(lower _).mpr ⟨(im _).mpr ⟨x,xy⟩,ne⟩,fun _ _ _ qv => into _ _ _ px xy _ _ qv⟩

include vertex born in
theoremₛ arrive_cohen
    (alg : BooleanZF.Cba_d pairs A₀ V₀ Z₀)
    (big : BooleanZF.Cba_d pairs A₁ V₁ Z₁)
    (tag : TaggedTop_d pairs f R A₁ V₁ Z₁ Λ)
    (above : ShowsBelow_d M R V₁ Λ Φ H)
    (cut : BooleanZF.Cbh_d pairs A J z A₀ V₀ Z₀ h)
    (mono : ∀ x y r, ent x r h → ent y r h → x = y)
    (inc : BooleanZF.Cbh_d pairs A₀ V₀ Z₀ A₁ V₁ Z₁ g)
    (inj : ∀ x y r, ent x r g → ent y r g → x = y)
    (comp : Composite_d M h g H)
    (pos : ∀ x, M.mem x E₀ ↔ M.mem x A₀ ∧ x ≠ Z₀)
    (move : KeepsFast_d M w E J W E₀ V₀ X₀ h)
    (preView : ∀ p, M.mem p u → ∃ x, M.mem x X₀ ∧ ∃ y, ent x y g ∧ ReadAcross_d M f R V₁ Λ p y)
    (pull : Pulled_d M Φ C N) (fast : Fast_d M w E E W J N) :
    Fast_d M w f e u R C := by
  obtain ⟨_,_,_,_,_,_,_,_,ep,_⟩ := vertex
  obtainₛ A',atop := ⟪y ∈ A₁ | ¬ y = Z₁⟫
  obtainₛ Y,im := ⟪y ∈ A₁ | ∃ x ∈ X₀, entry_sat_l(x,y,g)⟫
  have view p (hp : M.mem p u) : ∃ y, M.mem y Y ∧
      ∀ r P, M.mem r f → ent r P Λ → (ent r p R ↔ ent P y V₁) := by
    obtain_dep ⟨x,hx,y,xy,read⟩ := preView _ hp
    exact ⟨y,(im _).mpr ⟨inc.function.output_mem_of_pairMember xy,x,hx,xy⟩,read⟩
  have positive x y (hx : M.mem x E) (xy : ent x y h) : M.mem y E₀ :=
    (pos _).mpr ⟨cut.function.output_mem_of_pairMember xy,
      fun eq => ((ep x).mp hx).2 (mono x z y xy (eq.symm ▸ cut.zero))⟩
  have keep := project_composite Z alg big inc inj pos atop move
    (fun _ hy => ((im _).mp hy).2) positive comp
  exact fast_arrival Z view (tagged_positives Z tag atop) tag.2.2.2
    (tagged_positives Z born ep) above keep pull fast

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation

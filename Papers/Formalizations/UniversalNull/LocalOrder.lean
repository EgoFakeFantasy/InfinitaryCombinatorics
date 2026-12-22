import Formalizations.UniversalNull.StageValues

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
variable (alg : BooleanZF.Cba_d pairs A T z) (map : TaggedTop_d pairs d V A T z Φ)
    (within : ∀ p q, M.mem p d → ent p q V → M.mem q d)

include map alg within in
theoremₛ tagged_order : Cond_order_d M d V d := by
  refine ⟨?_,?_,fun _ hp h => (KP.mem_irrefl_d kp _ (within _ _ hp h)).elim⟩
  · intro p hp
    obtain_dep ⟨x,hx,px⟩ := map.1.1.2.2 _ hp
    exact (map.2.2.2 _ _ _ _ px px).mpr (alg.order.refl x hx)
  intro p q r hp hq hr pq qr
  obtain_dep ⟨x,hx,px⟩ := map.1.1.2.2 _ hp
  obtain_dep ⟨y,hy,qy⟩ := map.1.1.2.2 _ hq
  obtain_dep ⟨l,hl,rl⟩ := map.1.1.2.2 _ hr
  exact (map.2.2.2 _ _ _ _ px rl).mpr (alg.order.trans _ _ _ hx hy hl
    ((map.2.2.2 _ _ _ _ px qy).mp pq) ((map.2.2.2 _ _ _ _ qy rl).mp qr))

include map alg in
theoremₛ tagged_unit (hp : M.mem p d) :
    ∃ b, M.mem b d ∧ ∀ q, M.mem q d → ent q b V := by
  obtain_dep ⟨x,hx,px⟩ := map.1.1.2.2 _ hp
  obtain_dep ⟨y,sup⟩ := alg.sup A (fun _ h => h)
  have ne : y ≠ z := fun eq => map.2.1 p x px
    (alg.order.antisymm x z hx alg.bot_mem (eq ▸ sup.2.1 x hx) (alg.bot_le x hx))
  obtain_dep ⟨b,by'⟩ := map.2.2.1 _ sup.1 ne
  refine ⟨b,map.1.1.input_mem_of_pairMember by',?_⟩
  intro q hq
  obtain_dep ⟨t,ht,qt⟩ := map.1.1.2.2 _ hq
  exact (map.2.2.2 _ _ _ _ qt by').mpr (sup.2.1 _ ht)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation

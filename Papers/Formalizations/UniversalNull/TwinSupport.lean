import Formalizations.UniversalNull.TwinProjection
import Formalizations.UniversalNull.PetalDecision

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
variable (prep : Prepared pairs w a B R D S) (hv : M.mem v D)
    (rel : ∀ x y, ent x y L ↔ M.mem x v ∧ M.mem y v ∧ ent x y R)
    {Γ : M.Domain → Prop} (g₀ : Generic_d M v L v Γ)
    (hs : M.mem s D) (ht : M.mem t D) (hu : M.mem u D)
    (us : ent u s S) (ut : ent u t S)
local_alias "Base" => extension_l M zf v L v Γ
local_alias "zBase" => preserves_zfc_l (prep.sys.restricted_order Z hv rel) Z g₀
variable (tw : TwinProjection_d pairs s t u v R F G)
    {Ω : M.Domain → Prop} (gen : Generic_d M B R B Ω)
    (hit : ∃ x, M.mem x u ∧ Ω x) (fix : ∀ z, M.mem z v → (Γ z ↔ Ω z))

include prep hv hs ht hu us ut tw gen hit fix in
theoremₛ accept_both (hp : M.mem p s) (px : ent p x F) (yes : Ω p ∨ Ω x) :
    Accepted M G Γ p := by
  obtain_dep ⟨y,hy,py⟩ := tw.2.1.2.2 p hp
  refine ⟨y,py,(fix y hy).mpr ?_⟩
  have up := fun l (gl : M.mem l u ∧ Ω l) h => gen.upward l y gl.2 (prep.sys.inside _ hv _ hy).1
    (tw.2.2.2.1 p hp x y px py l gl.1 h)
  rcases yes with gp | gx
  · obtain_dep ⟨l,gl,lp⟩ := prep.sys.refine_hit Z gen hu hit hs us hp gp
    exact up _ gl (.inl lp)
  obtain_dep ⟨l,gl,lx⟩ := prep.sys.refine_hit Z gen hu hit ht ut (tw.1.1.1.output_mem_of_pairMember px) gx
  exact up _ gl (.inr lx)

include prep gen hs in
theoremₛ settle_below (read : ReadsIndex_d M w B R H s i) (hn : M.mem n w)
    (low : Lower_d M B R B (fun p => RowBit_d M H i n p)) (hp : M.mem p s) (gp : Ω p) :
    ∃ q, M.mem q s ∧ Ω q ∧ ent q p R ∧ ∀ r, M.mem r s → ent r q R →
      (RowBit_d M H i n r ↔ ∃ v, Ω v ∧ RowBit_d M H i n v) := by
  have meet : ∃ v, M.mem v s ∧ Ω v := ⟨p,hp,gp⟩
  have g := prep.sys.local_generic Z hs gen meet
  obtain_dep ⟨x,hx,gx,settle⟩ := petal_decision Z prep gen hs meet read hn low
  obtain_dep ⟨q,gq,qp,qx⟩ := g.directed _ _ ⟨hp,gp⟩ ⟨hx,gx⟩
  exact ⟨q,gq.1,gq.2,qp,fun r hr rq =>
    settle r hr ((prep.sys.localOrder hs).trans r q x hr gq.1 hx rq qx)⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation

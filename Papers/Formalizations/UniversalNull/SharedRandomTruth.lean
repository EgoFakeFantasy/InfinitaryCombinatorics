import Formalizations.UniversalNull.SharedTruth

/-! The common random successor on arbitrary random layers. Both lifted projections are obtained before the choice of a conditional rate or a cell. -/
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
open Samples Samples.Pricing Samples.Average Samples.Mesh Birth BooleanZF
open Forest Insertion Samples.Disintegration RandomInput
variable {Φ Ψ Δ Θ Φ₁ Ψ₁ Δ₁ Θ₁ H₁ N₁ B₁ : M.Domain}
    {b₂ H₂ T₂ t₂ W₂ C₂ S₂ c₂ f₂ D₂ V₂ F₂ k₂ Ψ₂ Φ₂ z₂ I₂ J₂ : M.Domain}
    (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (bs : BooleanStage_d pairs B R)
    (stage : RandomStage_d pairs w P B R b K H z A T t W C S c f D V F E k Ψ Φ)
    (part : PositivePart_d M D V z I J)
    (stage₂ : RandomStage_d pairs w P I J b₂ K₂ H₂ z A₂ T₂ t₂ W₂ C₂ S₂ c₂ f₂ D₂ V₂ F₂ E₂ k₂ Ψ₂ Φ₂)
variable {Q₂ u₂ Z₁ L₁ O₁ Ω φ κ : M.Domain}
    (table : ActualTable_d zf w B R b W t A T D F z V K Q X)
    (table₂ : ActualTable_d zf w I J b₂ W₂ t₂ A₂ T₂ D₂ F₂ z V₂ K₂ Q₂ X₂)
    (cols : PriceColumns_d pairs D V z I J K₂ H₂ z D₂ V₂ F₂ Φ₂ δ j)
open Prefix Compression
variable {I₀ J₀ h₀ h₂ Λ g₀ : M.Domain}
    (basis : CellBasis_d pairs w P N O I₀ J₀ z g₀ Λ Θ)
    (mask : MaskColumn_d pairs w P N I₀ Λ B R b t C S D h₀)
    (mask₂ : MaskColumn_d pairs w P N I₀ Λ I J b₂ t₂ C₂ S₂ D₂ h₂)
open Support
variable {Z₀ L₀ a' : M.Domain}
variable {δ' j' : M.Domain}
    (lo : RandomLayer_d zf w P N I₀ J₀ Λ z Z₀ L₀ a₀ B R b K H D V I J C Φ Ψ F δ' j' h₀ X)
    (hi : RandomLayer_d zf w P N I₀ J₀ Λ z D V z I J C K₂ H₂ D₂ V₂ I₂ J₂ C₂ Φ₂ Ψ₂ F₂ δ j h₂ X₂)
variable {B₀ R₀ H₀ D₀ F₀ Φ₀ Ψ₀ δ₀ j₀ h₁ B₃ R₃ b₃ H₃ K₃ D₃ V₃ I₃ J₃ C₃ Φ₃ Ψ₃ F₃ δ₁ j₃ h₃ X₃ χ χ₂ : M.Domain}
    (lower : RandomLayer_d zf w P N I₀ J₀ Λ z Y L o B₀ R₀ b₀ K₀ H₀ D₀ V₀ B₃ R₃ b₃ Φ₀ Ψ₀ F₀ δ₀ j₀ h₁ X₁)
    (upper : RandomLayer_d zf w P N I₀ J₀ Λ z D₀ V₀ z B₃ R₃ b₃ K₃ H₃ D₃ V₃ I₃ J₃ C₃ Φ₃ Ψ₃ F₃ δ₁ j₃ h₃ X₃)
    (chart : RealizesChange_d pairs w P U m)
variable {B₄ R₄ b₄ K₄ H₄ D₄ V₄ I₄ J₄ C₄ Φ₄ Ψ₄ F₄ δ₄ j₄ h₄ X₄ Z₄ L₄ o₄ : M.Domain}
    {l₀ l₁ i₀ i₁ : M.Domain}
    (root : RandomLayer_d zf w P N I₀ J₀ Λ z Z₄ L₄ o₄ B₄ R₄ b₄ K₄ H₄ D₄ V₄ I₄ J₄ C₄ Φ₄ Ψ₄ F₄ δ₄ j₄ h₄ X₄)
    (left : ProjectSection_d pairs B₀ R₀ B₄ R₄ p i₀)
    (right : ProjectSection_d pairs B R B₄ R₄ q i₁)
    (path₀ : InputPath_d pairs D₄ V₄ z Φ₄ Ψ₄ D₀ V₀ z Φ₀ Ψ₀ i₀ l₀)
    (path₁ : InputPath_d pairs D₄ V₄ z Φ₄ Ψ₄ D V z Φ Ψ i₁ l₁)
    (ha : M.mem a Y)
    (ns : NamedCharge_d M w B R b Y L o σ)
    (truth : CellTruth_d pairs B R b Y L σ a i₀ i₁)
    (lift : SampledLift_d zf w P N I₀ J₀ z g₀ Λ Θ B R b K H X C I J D V F h₀ Y L o K₀ H₀ D₀ V₀ δ₀ j₀ h₁ X₁ χ σ u)
local_alias "extB" => extension_l M zf B R B
local_alias "qv" => Qval_d M B R B
local_alias "ip" => fun {N : Structure.{u}} (zz : N.Models ZFC) =>
  kpair_interpretation_l N zz.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l zz)))
local_alias "checkB" => fun Γ (e : M.Domain → (extB Γ).Domain) =>
  ∀ x s, Check_d M b x s → Qval_d M B R B Γ s (e x)
variable {l₀' l₁' : M.Domain}
    (oldid : ∀ x y, ent x y m ↔ M.mem x P ∧ y = x)
    (act : InputChange_d pairs P D₀ V₀ z Φ₀ Ψ₀ m r₀ χ)
    (on₀ : ∀ x y, ent x y l₀' ↔ M.mem x I₄ ∧ ent x y l₀)
    (on₁ : ∀ x y, ent x y l₁' ↔ M.mem x I₄ ∧ ent x y l₁)
    (range₁ : ∀ x y, ent x y l₁' → M.mem y I)

section
variable (Z' : M.Models ZF)
local_alias "Ω₀" => kpair_interpretation_l M (And.left Z') (KP.exists_pair (ZF.modelsKP Z'))
set_predicate SharedRandomTruth_d / sharedRandomTruth_m () bound in M using Ω₀,Z',Z'.1 :=
  ⟪∀ w P N O I₀ J₀ z g₀ Λ Θ, Formula.satisfies_isOmega_iff(w) → Formula.satisfies_isPowerSet_iff(P,w) →
    cellBasis_sat_l(w,P,N,O,I₀,J₀,z,g₀,Λ,Θ) →
    ∃ m, (∀ x y, entry_sat_l(x,y,m) ↔ x ∈ P ∧ Formula.satisfies_extensionalEq_iff_eq(y,x)) ∧
      realizesChange_sat_l(w,P,P,m) ∧
    ∀ Z₀ L₀ a₀ B R b K H D V I J C Φ Ψ F δ' j' h₀ X, randomLayer_sat_l(w,P,N,I₀,J₀,Λ,z,Z₀,L₀,a₀,B,R,b,K,H,D,V,I,J,C,Φ,Ψ,F,δ',j',h₀,X) →
    ∀ Y L o B₀ R₀ b₀ K₀ H₀ D₀ V₀ B₃ R₃ b₃ Φ₀ Ψ₀ F₀ δ₀ j₀ h₁ X₁, randomLayer_sat_l(w,P,N,I₀,J₀,Λ,z,Y,L,o,B₀,R₀,b₀,K₀,H₀,D₀,V₀,B₃,R₃,b₃,Φ₀,Ψ₀,F₀,δ₀,j₀,h₁,X₁) →
    (∀ σ, namedCharge_sat_l(w,B,R,b,Y,L,o,σ) → ∃ r₀ χ u, entry_sat_l(P,r₀,Ψ₀) ∧
      inputChange_sat_l(P,D₀,V₀,z,Φ₀,Ψ₀,m,r₀,χ) ∧ sampledLift_sat_l(w,P,N,I₀,J₀,z,g₀,Λ,Θ,B,R,b,K,H,X,C,I,J,D,V,F,h₀,Y,L,o,K₀,H₀,D₀,V₀,δ₀,j₀,h₁,X₁,χ,σ,u)) ∧
    ∀ Z₄ L₄ o₄ B₄ R₄ b₄ K₄ H₄ D₄ V₄ I₄ J₄ C₄ Φ₄ Ψ₄ F₄ δ₄ j₄ h₄ X₄, randomLayer_sat_l(w,P,N,I₀,J₀,Λ,z,Z₄,L₄,o₄,B₄,R₄,b₄,K₄,H₄,D₄,V₄,I₄,J₄,C₄,Φ₄,Ψ₄,F₄,δ₄,j₄,h₄,X₄) →
    ∀ p q i₀ i₁, projectSection_sat_l(B₀,R₀,B₄,R₄,p,i₀) → projectSection_sat_l(B,R,B₄,R₄,q,i₁) →
    ∃ l₀ p' l₀' l₁ q' l₁',
      inputPath_sat_l(D₄,V₄,z,Φ₄,Ψ₄,D₀,V₀,z,Φ₀,Ψ₀,i₀,l₀) ∧
      inputPath_sat_l(D₄,V₄,z,Φ₄,Ψ₄,D,V,z,Φ,Ψ,i₁,l₁) ∧
      projectSection_sat_l(B₃,R₃,I₄,J₄,p',l₀') ∧ projectSection_sat_l(I,J,I₄,J₄,q',l₁') ∧
      (∀ x y, entry_sat_l(x,y,l₀') ↔ x ∈ I₄ ∧ entry_sat_l(x,y,l₀)) ∧
      (∀ x y, entry_sat_l(x,y,l₁') ↔ x ∈ I₄ ∧ entry_sat_l(x,y,l₁)) ∧
      ∀ r₀ χ σ u, inputChange_sat_l(P,D₀,V₀,z,Φ₀,Ψ₀,m,r₀,χ) →
        sampledLift_sat_l(w,P,N,I₀,J₀,z,g₀,Λ,Θ,B,R,b,K,H,X,C,I,J,D,V,F,h₀,Y,L,o,K₀,H₀,D₀,V₀,δ₀,j₀,h₁,X₁,χ,σ,u) →
        namedCharge_sat_l(w,I,J,C,D₀,V₀,z,u) ∧
        (truthOn_sat_l(B,R,b,i₀,i₁,σ) → truthOn_sat_l(I,J,C,l₀',l₁',u)) ∧
        ∀ a a', entry_sat_l(a,a',j₀) → cellTruth_sat_l(B,R,b,Y,L,σ,a,i₀,i₁) →
          cellTruth_sat_l(I,J,C,D₀,V₀,u,a',l₀',l₁')⟫
end

include onto in
theoremₛ shared_random_truth : SharedRandomTruth_d zf := by
  intro w P N O I₀ J₀ z g₀ Λ Θ hw py basis
  obtain_dep ⟨m,id,chart⟩ := identity_change Z hw py enum onto
  refine ⟨m,id,chart,?_⟩
  intro Z₀ L₀ a₀ B R b K H D V I J C Φ Ψ F δ' j' h₀ X lo
    Y L o B₀ R₀ b₀ K₀ H₀ D₀ V₀ B₃ R₃ b₃ Φ₀ Ψ₀ F₀ δ₀ j₀ h₁ X₁ lower
  refine ⟨fun _ => sampled_exists Z hw py enum onto basis lo lower chart,?_⟩
  intro Z₄ L₄ o₄ B₄ R₄ b₄ K₄ H₄ D₄ V₄ I₄ J₄ C₄ Φ₄ Ψ₄ F₄ δ₄ j₄ h₄ X₄ root p q i₀ i₁ left right
  obtain_dep ⟨l₀,p',l₀',path₀,first,on₀,_⟩ := lift_layer_path Z hw py enum onto lower root left
  obtain_dep ⟨l₁,q',l₁',path₁,next,on₁,_⟩ := lift_layer_path Z hw py enum onto lo root right
  refine ⟨l₀,p',l₀',l₁,q',l₁',path₀,path₁,first,next,on₀,on₁,?_⟩
  intro r₀ χ σ u act lift
  have bound x y (xy : ent x y l₁') := next.2.1.output_mem_of_pairMember xy
  refine ⟨sampled_charge Z hw py enum onto lift,shared_truth Z hw py enum onto basis lo lower root left
    right path₀ path₁ lift id act on₀ on₁ bound,?_⟩
  intro a a' aa truth
  have low := lower
  obtain_dep ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,cols,_⟩ := low
  exact shared_cell_truth Z hw py enum onto basis lo lower root left right path₀ path₁
    (cols.2.1.function.input_mem_of_pairMember aa) truth lift id act on₀ on₁ bound aa

def sharedRandomTruth : Sentence := ⟨sharedRandomTruth_m,sharedRandomTruth_m_freeClosed⟩

theoremₛ derives_sharedRandomTruth : Derives ZFC sharedRandomTruth := by
  apply Values.derive_on_countable_grounds
  intro N z enum onto η
  exact (sharedRandomTruth_sat_l (ZFC.models_zf_l z) η).mpr (shared_random_truth z enum onto)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation

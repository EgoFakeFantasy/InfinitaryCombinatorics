import Formalizations.UniversalNull.MaskSquare
import Formalizations.UniversalNull.TableChange
import Formalizations.UniversalNull.ForcePriced

/-! Fix one ground cell probability and two books before choosing any stages. The construction works simultaneously at all bases. -/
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
open RandomInput
variable {Φ Ψ Λ Ξ Δ Θ Φ₁ Ψ₁ Λ₁ Δ₁ y₁ B₁ G₁ H₁ N₁ O₁ : M.Domain}
open Forest Insertion Samples.Pricing
variable (stage : RandomStage_d pairs w P B R b K H z A T t W C S c f D V F E k Ψ Φ)
variable {B₀ R₀ K₃ H₀ C₀ S₀ f₀ F₀ G₀ k₀ : M.Domain}
    (old : RandomStage_d pairs w P B₀ R₀ b₀ K₃ H₀ o A₀ T₀ t₀ W₀ C₀ S₀ c₀ f₀ K₀ E₀ F₀ G₀ k₀ Ψ₁ Φ₁)
    (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (path : InputPath_d pairs K₀ E₀ o Φ₁ Ψ₁ D V z Φ Ψ Δ h)
open BooleanZF Samples Samples.Average Samples.Disintegration Birth Prefix Support
variable {χ₀ χ δ₀ L₀ L₁ j₀ j₁ m₀ J₀ I₀ I₁ J₁ Q₀ : M.Domain}
    (src : Cba_d pairs Y₀ L₀ a₀) (pos : PositivePart_d M Y₀ L₀ a₀ B₀ R₀)
    (dst : Cba_d pairs Y₁ L₁ a₁) (pos₁ : PositivePart_d M Y₁ L₁ a₁ B R)
    {h₀ h₁ : M.Domain}
open Samples.Mesh

variable (L₀ : kpair_convention_l.Interpretation M) in
set_predicate CellBasis_d / cellBasis_m (w P N O I J z g Λ Θ) in M using L₀ :=
  ⟪RandomInput.full_sat_l(w,P,N,O) ∧ regular_sat_l(N,O,I,J,z) ∧ BooleanZF.cba_sat_l(I,J,z) ∧
    cellPrice_sat_l(w,P,N,I,J,z,g) ∧ closedBook_sat_l(w,P,Λ) ∧ maskBook_sat_l(w,P,N,I,Θ)⟫

include hw py in
theoremₛ cell_basis (empty : ∀ i, ¬ M.mem i z) :
    ∃ N O I J g Λ Θ, CellBasis_d pairs w P N O I J z g Λ Θ := by
  obtain_dep ⟨N,O,rand⟩ := RandomInput.full_order Z hw py
  obtain_dep ⟨I,J,z',fam,em,rel,ground⟩ := ropen_completion_l zf rand.2.2.1
  have eq := Z.1.eq_of_same_members z' z (fun i => iff_of_false (em i) (empty i))
  subst z'
  have ro : Regular_d M N O I J z := ⟨fam,em,rel⟩
  obtain_dep ⟨g,data⟩ := exhaustive_probability Z w P N O I J z hw rand ro ground
  obtain_dep ⟨Λ,book⟩ := closed_book Z w P
  obtain_dep ⟨Θ,code⟩ := mask_book Z w P N I
  exact ⟨N,O,I,J,g,Λ,Θ,rand,ro,ground,data,book,code⟩

section
variable (L₂ : M.Models ZF)
local_alias "Q₂" => kpair_interpretation_l M (And.left L₂) (KP.exists_pair (ZF.modelsKP L₂))
set_predicate RatedInput_d / ratedInput_m (w P N I J Λ B R b K H z A T t W C S D V F Φ Y₁ L₁ a₁ δ j₁ h₁ X₁) in M using Q₂,L₂,L₂.1 :=
  ⟪priceColumns_sat_l(Y₁,L₁,a₁,B,R,K,H,z,D,V,F,Φ,δ,j₁) ∧
    maskColumn_sat_l(w,P,N,I,Λ,B,R,b,t,C,S,D,h₁) ∧
    inclusion_sat_l(I,J,z,D,V,z,h₁) ∧
    ∃ Q, actualTable_sat_l(w,B,R,b,W,t,A,T,D,F,z,V,K,Q,X₁)⟫
end

include hw py stage onto dst pos₁ in
theoremₛ stage_pricing (basis : CellBasis_d pairs w P N O I J z g Λ Θ) :
    ∃ δ j₁ h₁ X₁, RatedInput_d zf w P N I J Λ B R b K H z A T t W C S D V F Φ Y₁ L₁ a₁ δ j₁ h₁ X₁ := by
  obtain_dep ⟨δ,j₁,cols⟩ := price_columns Z stage dst pos₁
  obtain_dep ⟨rand,old,ground,data,book,_⟩ := basis
  obtain_dep ⟨ord,_,top,base,src,names,_,step,big,_,_,_,_,pr,coord,reg,alg,emb,_⟩ := stage
  obtain_dep ⟨u,ck,_⟩ := zf_check_l M zf step.base w
  obtain_dep ⟨v,cl,_⟩ := zf_check_l M zf step.base Λ
  obtain ⟨G,tab⟩ := core_table Z w P N I B R b u t v C
  obtain ⟨h₁,ff,map⟩ := occurrence_map Z big reg I G
  obtain_dep ⟨hom,inj,_⟩ := absolute_random Z ord step big reg alg pr coord base emb hw py names
    book rand old ck cl tab ff map ground data enum onto top
  obtain_dep ⟨Q,X₁,_,actual,_⟩ := section_integral Z ord step big reg alg pr coord base emb
    hw py names book rand old ck cl tab ff map ground data top enum onto src
  exact ⟨δ,j₁,h₁,X₁,cols,⟨u,v,G,ck,cl,tab,ff,map⟩,
    ⟨⟨hom.function,inj⟩,hom.zero,fun _ _ _ _ x y =>
      hom.toBh_d.mono_l pairs ground.toBoolean_d alg.toBoolean_d x y,hom.neg⟩,Q,actual⟩

include hw py stage onto dst pos₁ in
theoremₛ priced_change (basis : CellBasis_d pairs w P N O I J z g Λ Θ)
    (rated : RatedInput_d zf w P N I J Λ B R b K H z A T t W C S D V F Φ Y₁ L₁ a₁ δ j₁ h₁ X₁) (part : PositivePart_d M D V z I₁ J₁)
    (chart : RealizesChange_d pairs w P U m) :
    ∃ r χ, ent U r Ψ ∧ InputChange_d pairs P D V z Φ Ψ m r χ ∧
      (∀ x y, ent x y j₁ → ent y y χ) ∧
      ∀ E₀ V₀ d, Cond_order_d M E₀ V₀ E₀ → M.mem d E₀ →
        PricePersists_d M w K H z D V F I J h₁ g Λ Θ X₁ χ Y₁ L₁ a₁ δ j₁ E₀ V₀ d := by
  obtain_dep ⟨r,χ,ar,change,fixed⟩ :=
    chart.2 B R b K H z A T t W C S c f D V F E k Ψ Φ I₁ J₁ ⟨Y₁,L₁,a₁,dst,pos₁⟩ stage part
  obtain_dep ⟨rand,old,ground,data,book,code⟩ := basis
  obtain_dep ⟨cols,⟨u,v,G,ck,cl,tab,ff,map⟩,inc,Q,table⟩ := rated
  obtain_dep ⟨ord,_,top,base,ba,names,_,step,big,_,_,_,_,pr,coord,reg,alg,emb,_⟩ := stage
  refine ⟨r,χ,ar,change,?_,?_⟩
  · intro x y xy
    obtain_dep ⟨v,_,vy⟩ := (cols.2.2.2.1 _ _).mp xy
    exact fixed _ _ vy
  intro E₀ V₀ d od hd
  apply force_priced Z hw enum onto dst cols base ba alg ground inc od hd
  exact force_change Z hw py ord step big reg alg top names pr coord base emb book rand old
    ck cl tab ff map ba table ground data enum onto code inc change.1.toBh_d fixed od hd

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation

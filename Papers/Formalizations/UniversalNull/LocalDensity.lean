import Formalizations.UniversalNull.LocalCompression

/-! Local density for one data input when invariant under the moves supported at its key. -/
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
variable {Φ Ψ Δ Θ Φ₁ Ψ₁ Δ₁ Θ₁ H₁ N₁ B₁ : M.Domain}
    {b₂ H₂ T₂ t₂ W₂ C₂ S₂ c₂ f₂ D₂ V₂ F₂ k₂ Ψ₂ Φ₂ z₂ I₂ J₂ : M.Domain}
    (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (bs : BooleanStage_d pairs B R)
    (stage : RandomStage_d pairs w P B R b K H z A T t W C S c f D V F E k Ψ Φ)
    (part : PositivePart_d M D V z I J)
    (stage₂ : RandomStage_d pairs w P I J b₂ K₂ H₂ z A₂ T₂ t₂ W₂ C₂ S₂ c₂ f₂ D₂ V₂ F₂ E₂ k₂ Ψ₂ Φ₂)
    (split : BitSplit_d pairs w h l)
variable {B₀ R₀ K₃ H₀ C₀ S₀ f₀ G₀ F₀ k₀ D₀ V₀ Φ₀ Ψ₀ I₀ J₀ Δ₄ : M.Domain}
    (bs₀ : BooleanStage_d pairs B₀ R₀)
    (old : RandomStage_d pairs w P B₀ R₀ b₀ K₃ H₀ z A₀ T₀ t₀ W₀ C₀ S₀ c₀ f₀ D₀ V₀ F₀ G₀ k₀ Ψ₀ Φ₀)
    (pos : PositivePart_d M D₀ V₀ z I₀ J₀)
    (path : InputPath_d pairs D₀ V₀ z Φ₀ Ψ₀ D V z Φ Ψ Δ g)
    (leg : ProjectSection_d pairs I J I₀ J₀ q Δ₄)
    (res : ∀ i j, ent i j Δ₄ → ent i j g)
variable (grid : Prefix.Bits_d M w L O o e)
variable {α₁ : M.Domain}
open Prefix
variable {Γ Γ₁ π i₁ j₁ k₁ u₂ v₂ : M.Domain}
variable (back : ∀ s i x y, ent s i π → ent i x Φ₀ → ent s y Φ → ent y x q)

include hw py onto bs stage part bs₀ old pos path leg res back in
theoremₛ local_density (ps : ProjectSection_d pairs B R B₀ R₀ π Δ)
    (comp : Compresses_d pairs w P B₀ D₀ V₀ Φ₀ Ψ₀ I₀ Γ₁)
    (hi : M.mem i w) (hp : M.mem X I)
    (base : ∀ r, M.mem r B → ∃ q₀, LocalLeg_d pairs w P B R b A T C X i B₀ R₀ Γ₁ π Δ r q₀) :
    HasRectangle_d M I J Δ₄ Φ X := by
  obtain ⟨hx,nx⟩ := (part.1 _).mp hp
  obtain_dep ⟨U,d,r,⟨n,hn,a,ha,cyl⟩,hd,hr,strong⟩ :=
    robust_tube Z hw py enum onto stage hx nx
  obtain_dep ⟨q₀,loc⟩ := base r hr
  have ne : ∃ x, M.mem x U := ⟨a,(cyl a).mpr ⟨ha,fun _ _ => Iff.rfl⟩⟩
  have use := comp q₀ loc.1 i hi U (clopen_tube hn cyl) ne d hd
  exact local_rectangle Z hw py enum onto bs stage part bs₀ old pos path leg res back ps hp
    strong loc use

variable (Λ : kpair_convention_l.Interpretation M) in
set_predicate LocalDensity_d / localDensity_m () bound in M using Λ :=
  ⟪∀ w P B R b K H z A T t W C S c f D V F E k Ψ Φ I J
     B₀ R₀ b₀ K₃ H₀ A₀ T₀ t₀ W₀ C₀ S₀ c₀ f₀ D₀ V₀ F₀ G₀ k₀ Ψ₀ Φ₀ I₀ J₀ π Δ,
    Formula.satisfies_isOmega_iff(w) → Formula.satisfies_isPowerSet_iff(P,w) →
    booleanStage_sat_l(B,R) → randomStage_sat_l(w,P,B,R,b,K,H,z,A,T,t,W,C,S,c,f,D,V,F,E,k,Ψ,Φ) →
    positivePart_sat_l(D,V,z,I,J) → booleanStage_sat_l(B₀,R₀) →
    randomStage_sat_l(w,P,B₀,R₀,b₀,K₃,H₀,z,A₀,T₀,t₀,W₀,C₀,S₀,c₀,f₀,D₀,V₀,F₀,G₀,k₀,Ψ₀,Φ₀) →
    positivePart_sat_l(D₀,V₀,z,I₀,J₀) → projectSection_sat_l(B,R,B₀,R₀,π,Δ) →
    ∃ g q Δ₄, inputPath_sat_l(D₀,V₀,z,Φ₀,Ψ₀,D,V,z,Φ,Ψ,Δ,g) ∧
      projectSection_sat_l(I,J,I₀,J₀,q,Δ₄) ∧
      (∀ i j, entry_sat_l(i,j,Δ₄) ↔ i ∈ I₀ ∧ entry_sat_l(i,j,g)) ∧
      ∀ Γ, compresses_sat_l(w,P,B₀,D₀,V₀,Φ₀,Ψ₀,I₀,Γ) → ∀ i ∈ w, ∀ X ∈ I,
        (∀ r ∈ B, ∃ q₀, localLeg_sat_l(w,P,B,R,b,A,T,C,X,i,B₀,R₀,Γ,π,Δ,r,q₀)) →
        hasRectangle_sat_l(I,J,Δ₄,Φ,X)⟫

theoremₛ local_density_rule (enum : Nat → M.Domain) (onto : Function.Surjective enum) :
    LocalDensity_d pairs := by
  intro w P B R b K H z A T t W C S c f D V F E k Ψ Φ I J
     B₀ R₀ b₀ K₃ H₀ A₀ T₀ t₀ W₀ C₀ S₀ c₀ f₀ D₀ V₀ F₀ G₀ k₀ Ψ₀ Φ₀ I₀ J₀ π Δ
    hw py bs stage part bs₀ old pos ps
  obtain_dep ⟨g,q,Δ₄,sq⟩ := stable_random Z hw py enum onto ps.1 old stage pos.1 part.1
  have path := input_path_of_square Z old stage ps.2 sq
  have sq' := sq
  obtain_dep ⟨_,_,_,_,_,_,_,_,pr,sec,im,_,back,_⟩ := sq'
  have leg : ProjectSection_d pairs I J I₀ J₀ q Δ₄ :=
    ⟨part_projection Z pos part pr, part_section Z pos part pr sec⟩
  refine ⟨g,q,Δ₄,path,leg,im,?_⟩
  intro Γ comp i hi X hp base
  exact local_density Z hw py enum onto bs stage part bs₀ old pos path leg
    (fun _ _ t => ((im _ _).mp t).2) back ps comp hi hp base

def localDensity : Sentence := ⟨localDensity_m,localDensity_m_freeClosed⟩

theoremₛ derives_localDensity : Derives ZFC localDensity := by
  apply Values.derive_on_countable_grounds
  intro N z enum onto η
  exact (localDensity_sat_l (kpair_interpretation_l N z.1 (KP.exists_pair (ZF.modelsKP
    (ZFC.models_zf_l z)))) z.1 (ZFC.models_zf_l z) η).mpr (local_density_rule z enum onto)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation

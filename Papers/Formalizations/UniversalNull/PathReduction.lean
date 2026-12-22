import Formalizations.UniversalNull.PathSquare
import Formalizations.UniversalNull.StateSummand

/-! One state-preserving ambient map controls every pair of intermediate endpoints. Both correctness of projections and the extension of arbitrary state names descend. -/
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

section
variable (I₀ : kpair_convention_l.Interpretation M)

set_predicate Intermediate_d / intermediate_m (D V C S U R f g h I) in M using I₀ :=
  ⟪cond_order_sat_l(C,S,C) ∧ Insertion.projection_sat_l(C,S,D,V,f) ∧
    Insertion.projection_sat_l(U,R,C,S,g) ∧ section_sat_l(U,R,C,S,g,I) ∧ composite_sat_l(g,f,h)⟫

set_predicate PathReduction_d / pathReduction_m () bound in M using I₀ :=
  ⟪∀ w D V b C S c U R f g h I, Formula.satisfies_isOmega_iff(w) →
    Intermediate_d(D,V,C,S,U,R,f,g,h,I) → c ∈ C → (∀ p ∈ C, entry_sat_l(p,c,S)) →
    fa_sat_l(w,D,V,b,U,R,h) → fa_sat_l(w,C,S,c,U,R,g) →
    ∀ D₁ V₁ b₁ C₁ S₁ U₁ R₁ f₁ g₁ h₁ I₁ L K J,
      cond_order_sat_l(D₁,V₁,D₁) → b₁ ∈ D₁ → (∀ p ∈ D₁, entry_sat_l(p,b₁,V₁)) →
      Intermediate_d(D₁,V₁,C₁,S₁,U₁,R₁,f₁,g₁,h₁,I₁) →
      limitFace_sat_l(D,V,b,U,R,h,D₁,V₁,U₁,R₁,h₁,L,K) →
      stateSquare_sat_l(w,D,V,b,U,R,h,D₁,V₁,b₁,U₁,R₁,h₁,L,K) →
      (∃ q, Insertion.projection_sat_l(C₁,S₁,C,S,q) ∧ section_sat_l(C₁,S₁,C,S,q,J)) →
      (∀ x y a, entry_sat_l(x,y,I) → entry_sat_l(y,a,K) →
        ∃ t, entry_sat_l(x,t,J) ∧ entry_sat_l(t,a,I₁)) →
      fa_sat_l(w,D,V,b,C,S,f) ∧ fa_sat_l(w,D₁,V₁,b₁,C₁,S₁,f₁) ∧
      limitFace_sat_l(D,V,b,C,S,f,D₁,V₁,C₁,S₁,f₁,L,J) ∧
      stateSquare_sat_l(w,D,V,b,C,S,f,D₁,V₁,b₁,C₁,S₁,f₁,L,J)⟫
end

theoremₛ path_reduction (enum : Nat → M.Domain) (onto : Function.Surjective enum) :
    PathReduction_d pairs := by
  intro w D V b C S c U R f g h I hw src hc high all over
    D₁ V₁ b₁ C₁ S₁ U₁ R₁ f₁ g₁ h₁ I₁ L K J od₁ hb₁ top₁ dst full price topmap move
  obtain ⟨oc,pr,pg,sec,comp⟩ := src
  obtain ⟨oc₁,pr₁,pg₁,sec₁,comp₁⟩ := dst
  obtain_dep ⟨od,ou,ph,hb,top,⟨p,proj,lift⟩,⟨r,_,up⟩,correct⟩ := full
  obtain_dep ⟨q,pq,adj⟩ := topmap
  have fa := fa_shrink Z od oc pr hb top enum onto ou pg ph comp all
  have sq := path_square Z hw od hb top oc hc high ou pr pg ph comp sec od₁ hb₁ top₁
    oc₁ pr₁ pg₁ comp₁ sec₁ proj lift price enum onto over adj.1 move up.1
  refine ⟨fa,fa_of_square Z od oc pr hb top enum onto od₁ oc₁ pr₁ hb₁ top₁ fa sq,
    ⟨od,oc,pr,hb,top,⟨p,proj,lift⟩,⟨q,pq,adj⟩,?_⟩,sq⟩
  intro x t i j xt xi tj
  obtain_dep ⟨y,hy,xy⟩ := sec.1.2.2 _ (adj.1.input_mem_of_pairMember xt)
  obtain_dep ⟨a,_,ya⟩ := up.1.2.2 _ hy
  obtain_dep ⟨s,xs,sa⟩ := move _ _ _ xy ya
  obtain rfl := adj.1.1.2 _ _ _ xt xs
  exact correct _ _ _ _ ya ((comp _ _).mpr ⟨x,sec.2.1 _ _ xy,xi⟩)
    ((comp₁ _ _).mpr ⟨t,sec₁.2.1 _ _ sa,tj⟩)

def pathReduction : Sentence := ⟨pathReduction_m,pathReduction_m_freeClosed⟩

theoremₛ derives_pathReduction : Derives ZFC pathReduction := by
  apply Values.derive_on_countable_grounds
  intro N z enum onto η
  exact (pathReduction_sat_l (kpair_interpretation_l N z.1 (KP.exists_pair (ZF.modelsKP
    (ZFC.models_zf_l z)))) z.1 (ZFC.models_zf_l z) η).mpr (path_reduction z enum onto)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation

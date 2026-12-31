import Formalizations.UniversalNull.TileMeet
import Formalizations.UniversalNull.RandomTiles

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


variable (I₀ : kpair_convention_l.Interpretation M) in
set_predicate FiniteRectangles_d / finiteRectangles_m () bound in M using I₀ :=
  ⟪∀ w P D V b E J c q Δ D₀ V₀ o₀ P₀ L₀ p₀ Φ₀ Q U m r Θ,
    Formula.satisfies_isOmega_iff(w) → Formula.satisfies_isPowerSet_iff(P,w) →
    BooleanZF.cba_sat_l(D₀,V₀,o₀) → positivePart_sat_l(D₀,V₀,o₀,D,V) → booleanStage_sat_l(E,J) →
    projectSection_sat_l(E,J,D,V,q,Δ) → projectSection_sat_l(D,V,P₀,L₀,p₀,Φ₀) →
    cond_order_sat_l(Q,U,Q) → Insertion.projection_sat_l(Q,U,P₀,L₀,m) →
    projectSection_sat_l(E,J,Q,U,r,Θ) → tiles_sat_l(P₀,L₀,V,U,p₀,m,q,r) →
    ∀ K B z A T t W C S y f H O G N k Ψ Φ,
      randomStage_sat_l(w,P,D,V,b,K,B,z,A,T,t,W,C,S,y,f,H,O,G,N,k,Ψ,Φ) →
    ∀ K₁ B₁ A₁ T₁ t₁ W₁ X R y₁ g H₁ O₁ G₁ N₁ l Ψ₁ Φ₁,
      randomStage_sat_l(w,P,E,J,c,K₁,B₁,z,A₁,T₁,t₁,W₁,X,R,y₁,g,H₁,O₁,G₁,N₁,l,Ψ₁,Φ₁) →
    ∀ a a₁ O' O'', positivePart_sat_l(H,O,z,a,O') → positivePart_sat_l(H₁,O₁,z,a₁,O'') →
    ∃ F p I π π₁ s t' u v, stableRandom_sat_l(w,D,V,b,E,J,q,C,H,O,Φ,Ψ,X,H₁,O₁,Φ₁,Ψ₁,z,a,a₁,F,p,I) ∧
      projectSection_sat_l(a,O',D,V,π,Φ) ∧ projectSection_sat_l(a₁,O'',E,J,π₁,Φ₁) ∧
      projectSection_sat_l(a₁,O'',a,O',p,I) ∧ projectSection_sat_l(a,O',P₀,L₀,s,t') ∧
      composite_sat_l(π,p₀,s) ∧ composite_sat_l(Φ₀,Φ,t') ∧
      projectSection_sat_l(a₁,O'',Q,U,u,v) ∧ composite_sat_l(π₁,r,u) ∧ composite_sat_l(Θ,Φ₁,v) ∧
      tiles_sat_l(P₀,L₀,O',U,s,m,p,u) ∧
      ∀ x i h j y d e, entry_sat_l(x,i,s) → entry_sat_l(h,j,m) → entry_sat_l(x,y,I) →
        entry_sat_l(h,d,v) → BooleanZF.meet_sat_d(H₁,O₁,y,d,e) →
        (¬ Formula.satisfies_extensionalEq_iff_eq(e,z) ↔ cmp_sat_l(P₀,L₀,P₀,i,j))⟫

theoremₛ finite_rectangles (enum : Nat → M.Domain) (onto : Function.Surjective enum) :
    FiniteRectangles_d pairs := by
  rintro w P D V b E J c q Δ D₀ V₀ o₀ P₀ L₀ p₀ Φ₀ Q U m r Θ hw py alg part target
    ⟨pq,king⟩ ⟨left,lc⟩ oq side ⟨second,right⟩ tiles K B z A T t W C S y f H O G N k Ψ Φ one
    K₁ B₁ A₁ T₁ t₁ W₁ X R y₁ g H₁ O₁ G₁ N₁ l Ψ₁ Φ₁ two a a₁ O' O'' old new
  obtain_dep ⟨F,p,I,π,π₁,s,t',u,v,stable,pd,px,pj,lower,comp,lift,upper,aux,route,joint⟩ :=
    random_tiles Z hw py enum onto pq one two part alg target old new king left lc side oq second right tiles
  obtain_dep ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,big,_⟩ := two
  refine ⟨F,p,I,π,π₁,s,t',u,v,stable,pd,px,pj,lower,comp,lift,upper,aux,route,joint,?_⟩
  intro x i h j y d e xi hj xy hd meet
  exact tile_meet_iff Z lower.1 side pj.1 upper.1 pj.2 upper.2 big new joint xi hj xy hd meet

def finiteRectangles : Sentence := ⟨finiteRectangles_m,finiteRectangles_m_freeClosed⟩

theoremₛ derives_finiteRectangles : Derives ZFC finiteRectangles := by
  apply Values.derive_on_countable_grounds
  intro N z enum onto η
  exact (finiteRectangles_sat_l (kpair_interpretation_l N z.1 (KP.exists_pair (ZF.modelsKP
    (ZFC.models_zf_l z)))) z.1 (ZFC.models_zf_l z) η).mpr (finite_rectangles z enum onto)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation

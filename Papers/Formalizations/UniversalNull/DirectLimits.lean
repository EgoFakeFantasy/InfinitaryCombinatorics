import Formalizations.UniversalNull.ThreadRates
import Formalizations.UniversalNull.ThreadAdjunction

/-! The direct limit of one path of the diagram. The same choices of limits work for all vertical projections, and all old state names are extended over these limits. -/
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
variable {θ θ₀ θ₁ u₂ v₀ v₁ v₂ f₀ f₁ F₀ F₁ D₀ D₁ O₀ O₁ R₀ R₁ S₀ S₁ : M.Domain}

section
variable (I₀ : kpair_convention_l.Interpretation M)
set_predicate VerticalChain_d / verticalChain_m (θ E A B G F) in M using I₀ :=
  ⟪orderChain_sat_l(θ,E,A) ∧ orderChain_sat_l(θ,B,G) ∧ chainMaps_sat_l(θ,E,A,B,G,F) ∧
    ∀ i ∈ θ, ∀ D V U T f, orderAt_sat_l(E,i,D,V) → orderAt_sat_l(B,i,U,T) → entry_sat_l(i,f,F) →
      Insertion.projection_sat_l(D,V,U,T,f)⟫

end

section
variable (M : Structure.{u})
set_predicate ContinuousPrices_d / continuousPrices_m (w θ E A B G F H) in M :=
  ⟪singleRow_sat_l(H) ∧ (∀ i ∈ θ, ∃ b, entry_sat_l(i,b,H)) ∧
    (∀ i ∈ θ, ∀ D V b, orderAt_sat_l(B,i,D,V) → entry_sat_l(i,b,H) → b ∈ D ∧
      ∀ p ∈ D, entry_sat_l(p,b,V)) ∧
    (∀ j ∈ θ, ∀ i ∈ j, Formula.satisfies_isSuccessor_iff(j,i) →
      ∀ D V b C S f U T c X R h L I, stackEntry_sat_l(E,B,F,H,i,D,V,b,C,S,f) →
        stackEntry_sat_l(E,B,F,H,j,U,T,c,X,R,h) → stackLink_sat_l(A,G,i,j,L,I) →
        stateSquare_sat_l(w,D,V,b,C,S,f,U,T,c,X,R,h,L,I)) ∧
    ∀ k ∈ θ, (∃ i, i ∈ k) → (∀ j ∈ k, ∃ i ∈ k, j ∈ i) →
      ∀ X R, orderAt_sat_l(E,k,X,R) → ∀ y ∈ X, ∃ x ∈ X, ∃ i ∈ k,
        ∃ g I p, priceLink_sat_l(A,i,k,g,I) ∧ entry_sat_l(p,x,I) ∧ entry_sat_l(x,y,R)⟫
end

variable (I₀ : kpair_convention_l.Interpretation M) in
set_predicate DirectLimits_d / directLimits_m () bound in M using I₀ :=
  ⟪(∀ θ E A, orderChain_sat_l(θ,E,A) →
      (∃ X R, threadLimit_sat_l(θ,E,A,X,R)) ∧
      ∀ X R, threadLimit_sat_l(θ,E,A,X,R) →
        (∀ i ∈ θ, ∀ D V, orderAt_sat_l(E,i,D,V) →
          ∃ f L, threadLeg_sat_l(θ,E,A,X,i,L) ∧ Insertion.projection_sat_l(X,R,D,V,f) ∧
            section_sat_l(X,R,D,V,f,L)) ∧
        (∀ j ∈ θ, ∀ i ∈ j, ∀ f L I J, priceLink_sat_l(A,i,j,f,L) → threadLeg_sat_l(θ,E,A,X,j,I) →
          threadLeg_sat_l(θ,E,A,X,i,J) → composite_sat_l(L,I,J)) ∧
        ∀ x ∈ X, ∃ i ∈ θ, ∃ L p, threadLeg_sat_l(θ,E,A,X,i,L) ∧ entry_sat_l(p,x,L)) ∧
    ∀ θ E A B G F X R Y T, verticalChain_sat_l(θ,E,A,B,G,F) →
      threadLimit_sat_l(θ,E,A,X,R) → threadLimit_sat_l(θ,B,G,Y,T) →
      ∃ h, threadMap_sat_l(θ,A,G,F,X,Y,h) ∧ Insertion.projection_sat_l(X,R,Y,T,h) ∧
        (∀ K, chainMaps_sat_l(θ,B,G,E,A,K) →
          (∀ i ∈ θ, ∀ D V U T f g, orderAt_sat_l(E,i,D,V) → orderAt_sat_l(B,i,U,T) →
            entry_sat_l(i,f,F) → entry_sat_l(i,g,K) → section_sat_l(D,V,U,T,f,g)) →
          ∃ l, threadMap_sat_l(θ,G,A,K,Y,X,l) ∧ section_sat_l(X,R,Y,T,h,l)) ∧
        ∀ w H, Formula.satisfies_isOmega_iff(w) → (∃ i, i ∈ θ) → (∀ j ∈ θ, ∃ i ∈ θ, j ∈ i) →
          continuousPrices_sat_l(w,θ,E,A,B,G,F,H) →
          ∃ c ∈ Y, (∀ y ∈ Y, entry_sat_l(y,c,T)) ∧
            ∀ i ∈ θ, ∀ D V b C S f L I, stackEntry_sat_l(E,B,F,H,i,D,V,b,C,S,f) →
              threadLeg_sat_l(θ,B,G,Y,i,L) → threadLeg_sat_l(θ,E,A,X,i,I) →
              stateSquare_sat_l(w,D,V,b,C,S,f,Y,T,c,X,R,h,L,I) ∧
              (fa_sat_l(w,D,V,b,C,S,f) → fa_sat_l(w,Y,T,c,X,R,h))⟫

theoremₛ direct_limits (enum : Nat → M.Domain) (onto : Function.Surjective enum) : DirectLimits_d pairs := by
  constructor
  · intro θ E A line
    refine ⟨thread_limit Z line,?_⟩
    intro X R lim
    refine ⟨?_,?_,fun _ hx => leg_covers Z line lim hx⟩
    · intro i hi D V e
      obtain_dep ⟨L,l⟩ := thread_leg Z line lim hi
      obtain_dep ⟨f,a⟩ := leg_section Z line lim hi e l
      exact ⟨f,L,l,a⟩
    intro j hj i ij f L I J a b' d
    exact leg_composite Z line hj ij a b' d
  rintro θ E A B G F X R Y T ⟨line,baseLine,maps,proj⟩ high low
  obtain_dep ⟨h,m⟩ := make_thread_map Z line baseLine high.1 low.1 maps
  have ph := thread_map_projection Z line baseLine high.1 low.1 high.2.1 low.2.1 maps proj m
  refine ⟨h,m,ph,?_,?_⟩
  · intro K splits sec
    obtain_dep ⟨l,v⟩ := make_thread_map Z baseLine line low.1 high.1 splits
    exact ⟨l,v,thread_map_section Z line baseLine high.1 low.1 high.2.1 low.2.1 maps proj m splits sec v⟩
  rintro w H hw ⟨k,hk⟩ lim ⟨tops,issued,crown,steps,cont⟩
  obtain_dep ⟨D,V,e,_⟩ := baseLine.2.2.2.1 _ hk
  obtain_dep ⟨b,kb⟩ := issued _ hk
  obtain_dep ⟨hb,top⟩ := crown _ hk _ _ _ e kb
  obtain_dep ⟨c,hc,unit⟩ := leg_top Z baseLine low hk e hb top
  refine ⟨c,hc,unit,?_⟩
  intro i hi D V b C S f L I a l u
  exact thread_rates Z hw line baseLine maps tops issued crown proj steps cont high low m lim hc unit
    enum onto hi a l u

def directLimits : Sentence := ⟨directLimits_m,directLimits_m_freeClosed⟩

theoremₛ derives_directLimits : Derives ZFC directLimits := by
  apply Values.derive_on_countable_grounds
  intro N z enum onto η
  exact (directLimits_sat_l (kpair_interpretation_l N z.1 (KP.exists_pair (ZF.modelsKP
    (ZFC.models_zf_l z)))) z.1 (ZFC.models_zf_l z) η).mpr (direct_limits z enum onto)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation

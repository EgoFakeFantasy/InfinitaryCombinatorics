import Formalizations.UniversalNull.GridRates
import Formalizations.UniversalNull.ShrinkSquare
import Formalizations.UniversalNull.SquareChain

/-! State squares for Sections 6 and 8. Quantify over every old state name, preserving values along the indicated upper map. -/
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

variable (J₀ : kpair_convention_l.Interpretation M) in
set_predicate StateSquares_d / stateSquares_m () bound in M using J₀ :=
  ⟪∀ w D V b, Formula.satisfies_isOmega_iff(w) → cond_order_sat_l(D,V,D) →
    b ∈ D → (∀ p ∈ D, entry_sat_l(p,b,V)) →
    ∀ C S f, cond_order_sat_l(C,S,C) → Insertion.projection_sat_l(C,S,D,V,f) →
    (fa_sat_l(w,D,V,b,C,S,f) ↔ ∃ t, namedRate_sat_l(w,D,V,b,C,S,f,t)) ∧
    (∀ U R g h I, cond_order_sat_l(U,R,U) → Insertion.projection_sat_l(U,R,C,S,g) →
      Insertion.projection_sat_l(U,R,D,V,h) → composite_sat_l(g,f,h) → section_sat_l(U,R,C,S,g,I) →
      (∀ c ∈ C, (∀ x ∈ C, entry_sat_l(x,c,S)) → ∀ L,
        (∀ i j, entry_sat_l(i,j,L) ↔ i ∈ D ∧ Formula.satisfies_extensionalEq_iff_eq(j,i)) →
        fa_sat_l(w,C,S,c,U,R,g) → stateSquare_sat_l(w,D,V,b,C,S,f,D,V,b,U,R,h,L,I)) ∧
      ∀ A T a Y W k L J K, Formula.satisfies_isFunctionFromTo_iff(J,Y,C) →
        composite_sat_l(J,I,K) → stateSquare_sat_l(w,A,T,a,Y,W,k,D,V,b,U,R,h,L,K) →
        stateSquare_sat_l(w,A,T,a,Y,W,k,D,V,b,C,S,f,L,J)) ∧
    ∀ U T g c L X R h, cond_order_sat_l(U,T,U) → Insertion.projection_sat_l(U,T,D,V,g) →
      section_sat_l(U,T,D,V,g,L) → c ∈ U → (∀ p ∈ U, entry_sat_l(p,c,T)) →
      (grid_sat_l(C,S,U,T,f,g,X,R) → Insertion.projection_sat_l(X,R,U,T,h) →
        (∀ x u, entry_sat_l(x,u,h) ↔ x ∈ X ∧ ∃ p, kpair_sat_l(x,p,u)) →
        ∃ I, leftColumn_sat_l(C,f,L,I) ∧ Formula.satisfies_isFunctionFromTo_iff(I,C,X) ∧
          (∀ F, (∀ x p, entry_sat_l(x,p,F) ↔ x ∈ X ∧ ∃ u, kpair_sat_l(x,p,u)) →
            section_sat_l(X,R,C,S,F,I)) ∧ stateSquare_sat_l(w,D,V,b,C,S,f,U,T,c,X,R,h,L,I)) ∧
      ∀ I, stateSquare_sat_l(w,D,V,b,C,S,f,U,T,c,X,R,h,L,I) →
        (cond_order_sat_l(X,R,X) → Insertion.projection_sat_l(X,R,U,T,h) →
          fa_sat_l(w,D,V,b,C,S,f) → fa_sat_l(w,U,T,c,X,R,h)) ∧
        ∀ A J a B W j k F G H K, cond_order_sat_l(A,J,A) → Insertion.projection_sat_l(A,J,U,T,k) →
          section_sat_l(A,J,U,T,k,F) → a ∈ A → (∀ p ∈ A, entry_sat_l(p,a,J)) →
          stateSquare_sat_l(w,U,T,c,X,R,h,A,J,a,B,W,j,F,G) → composite_sat_l(L,F,H) →
          composite_sat_l(I,G,K) → stateSquare_sat_l(w,D,V,b,C,S,f,A,J,a,B,W,j,H,K)⟫

theoremₛ state_squares_in_model (enum : Nat → M.Domain) (onto : Function.Surjective enum) :
    StateSquares_d pairs := by
  intro w D V b hw od hb top C S f oc pr
  refine ⟨named_prices Z od oc pr hb top enum onto,?_,?_⟩
  · intro U R g h I ou pg ph comp sec
    exact ⟨fun _ hc high _ => lift_square Z hw od oc pr hb top ou pg ph comp sec hc high enum onto,
      fun _ _ _ _ _ _ _ _ _ => shrink_square Z od oc pr hb top pg comp sec enum onto⟩
  intro U T g c L X R h ou right sec hc high
  constructor
  · intro grid ph co
    obtain_dep ⟨I,col,fi,adj⟩ := grid_section Z pr sec grid
    exact ⟨I,col,fi,adj,grid_rates Z hw od oc pr hb top ou right sec hc high grid ph co enum onto col fi⟩
  intro I sq
  exact ⟨fun ox ph fa => fa_of_square Z od oc pr hb top enum onto ou ox ph hc high fa sq,
    fun _ _ _ _ _ _ _ _ _ _ _ oa next up ha highA =>
      square_chain Z hw od hb top ou right sec hc high enum onto oa next up ha highA sq⟩

def stateSquares : Sentence := ⟨stateSquares_m,stateSquares_m_freeClosed⟩

theoremₛ derives_stateSquares : Derives ZFC stateSquares := by
  apply Values.derive_on_countable_grounds
  intro N z enum onto η
  exact (stateSquares_sat_l (kpair_interpretation_l N z.1 (KP.exists_pair (ZF.modelsKP
    (ZFC.models_zf_l z)))) z.1 (ZFC.models_zf_l z) η).mpr (state_squares_in_model z enum onto)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation

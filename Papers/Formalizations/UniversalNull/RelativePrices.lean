import Formalizations.UniversalNull.FaUnit
import Formalizations.UniversalNull.FaCohen
import Formalizations.UniversalNull.FaGrid
import Formalizations.UniversalNull.FaRandom
import Formalizations.UniversalNull.FaRestriction

/-! Object-theoretic calculus for the relative strictly positive finitely additive state condition of Section 6. -/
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
set_predicate RelativePrices_d / relativePrices_m () bound in M using J₀ :=
  ⟪∀ w D V b, Formula.satisfies_isOmega_iff(w) → cond_order_sat_l(D,V,D) →
    b ∈ D → (∀ p ∈ D, entry_sat_l(p,b,V)) →
    (restricted_sat_l(D,V,V) → (∀ p ∈ D, ∀ q ∈ D, ∃ r ∈ D,
      entry_sat_l(r,p,V) ∧ entry_sat_l(r,q,V)) → orderPrice_sat_l(w,D,V)) ∧
    ∀ C S f, cond_order_sat_l(C,S,C) → Insertion.projection_sat_l(C,S,D,V,f) →
      (orderPrice_sat_l(w,C,S) → orderPrice_sat_l(w,D,V)) ∧
      (fa_sat_l(w,D,V,b,C,S,f) → orderPrice_sat_l(w,D,V) → orderPrice_sat_l(w,C,S)) ∧
      ((∀ p q i j, entry_sat_l(p,i,f) → entry_sat_l(q,j,f) → entry_sat_l(i,j,V) →
        entry_sat_l(p,q,S)) → fa_sat_l(w,D,V,b,C,S,f)) ∧
      (∀ F J g, ordinary_sat_l(D,V,F,J,C,S) → Insertion.projection_sat_l(C,S,F,J,g) →
        coords_sat_l(C,f,g) → Formula.satisfies_cardinalLessOrEqual_iff(F,w) →
        fa_sat_l(w,D,V,b,C,S,f)) ∧
      (∀ A T t W, RandomInput.factorNames_sat_l(D,V,A,T,t) →
        two_step_sat_l(D,V,D,b,A,T,W,C,S) →
        (∀ x p, entry_sat_l(x,p,f) ↔ x ∈ C ∧ ∃ s, kpair_sat_l(x,p,s)) →
        fa_sat_l(w,D,V,b,C,S,f)) ∧
      (∀ U R g h, cond_order_sat_l(U,R,U) → Insertion.projection_sat_l(U,R,C,S,g) →
        Insertion.projection_sat_l(U,R,D,V,h) → composite_sat_l(g,f,h) →
        (fa_sat_l(w,D,V,b,U,R,h) → fa_sat_l(w,D,V,b,C,S,f)) ∧
        ∀ c ∈ C, (∀ p ∈ C, entry_sat_l(p,c,S)) → fa_sat_l(w,D,V,b,C,S,f) →
          fa_sat_l(w,C,S,c,U,R,g) → fa_sat_l(w,D,V,b,U,R,h)) ∧
      ∀ U T g c X R h, fa_sat_l(w,D,V,b,C,S,f) → cond_order_sat_l(U,T,U) →
        Insertion.projection_sat_l(U,T,D,V,g) → c ∈ U → (∀ u ∈ U, entry_sat_l(u,c,T)) →
        grid_sat_l(C,S,U,T,f,g,X,R) → Insertion.projection_sat_l(X,R,U,T,h) →
        (∀ x u, entry_sat_l(x,u,h) ↔ x ∈ X ∧ ∃ p, kpair_sat_l(x,p,u)) →
        fa_sat_l(w,U,T,c,X,R,h)⟫

theoremₛ relative_prices_in_model (enum : Nat → M.Domain) (onto : Function.Surjective enum) :
    RelativePrices_d pairs := by
  intro w D V b hw od hb top
  refine ⟨directed_order_price Z hw od hb,?_⟩
  intro C S f oc pr
  refine ⟨order_price_down Z od oc pr,fa_upward Z hw od oc pr hb top enum onto,
    fa_reflect Z hw od oc pr hb top enum onto,
    fun _ _ _ => fa_countable_factor Z hw od oc pr hb top enum onto,
    fun _ _ _ _ => fa_random Z hw od oc pr top enum onto,?_,
    fun _ _ _ _ _ _ _ => fa_grid Z hw od oc pr hb top enum onto⟩
  intro U R g h ou pg ph comp
  exact ⟨fa_shrink Z od oc pr hb top enum onto ou pg ph comp,
    fun _ hc high a b' => fa_transitive Z hw od oc pr hb top enum onto ou pg hc high a b' ph comp⟩

def relativePrices : Sentence := ⟨relativePrices_m,relativePrices_m_freeClosed⟩

theoremₛ derives_relativePrices : Derives ZFC relativePrices := by
  apply Values.derive_on_countable_grounds
  intro N z enum onto η
  exact (relativePrices_sat_l (kpair_interpretation_l N z.1 (KP.exists_pair (ZF.modelsKP
    (ZFC.models_zf_l z)))) z.1 (ZFC.models_zf_l z) η).mpr (relative_prices_in_model z enum onto)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation

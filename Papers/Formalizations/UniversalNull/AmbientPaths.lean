import Formalizations.UniversalNull.PathIdentity
import Formalizations.UniversalNull.PathComposition
import Formalizations.UniversalNull.AmbientDescent

/-! State squares on actual subalgebras. Positive presentations exist, paths compose, and a common ambient map restricts to every intermediate endpoint admitting a positive quotient state. -/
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
open BooleanZF Compression Insertion Support
variable {A' B' T' H' V' D' Q' C' U' S' b' c' R' X' Y' z' f' g' h' I' : M.Domain}
open Forest Samples
variable (alg : Cba_d pairs H T z) (left : Old_d pairs H T z Q)
    (mid : Old_d pairs H T z A) (sub : M.MemberSubset Q A)
    (big : Cba_d pairs H' T' z') (left' : Old_d pairs H' T' z' Q')
    (mid' : Old_d pairs H' T' z' A') (sub' : M.MemberSubset Q' A')
    (hom : Cbh_d pairs H T z H' T' z' F)
    (inj : ∀ x y t, ent x t F → ent y t F → x = y)

variable (I₀ : kpair_convention_l.Interpretation M) in
set_predicate AmbientPaths_d / ambientPaths_m () bound in M using I₀ :=
  ⟪∀ w H T z Q A, Formula.satisfies_isOmega_iff(w) → BooleanZF.cba_sat_l(H,T,z) →
    (∃ x ∈ H, ¬ Formula.satisfies_extensionalEq_iff_eq(x,z)) →
    old_sat_l(H,T,z,Q) → old_sat_l(H,T,z,A) → Q ⊆ A →
    (∃ D V b C S c f, orderPair_sat_l(T,z,Q,A,D,V,b,C,S,c,f)) ∧
    pricesOver_sat_l(w,T,z,Q,Q) ∧
    (∀ F, (∀ x y, entry_sat_l(x,y,F) ↔ x ∈ H ∧ Formula.satisfies_extensionalEq_iff_eq(y,x)) →
      pathMap_sat_l(w,T,z,Q,A,T,z,Q,A,F)) ∧
    (pricesOver_sat_l(w,T,z,Q,H) → pricesOver_sat_l(w,T,z,Q,A)) ∧
    ∀ H₁ T₁ z₁ Q₁ A₁ F, BooleanZF.cba_sat_l(H₁,T₁,z₁) → old_sat_l(H₁,T₁,z₁,Q₁) →
      old_sat_l(H₁,T₁,z₁,A₁) → Q₁ ⊆ A₁ → BooleanZF.cbh_sat_l(H,T,z,H₁,T₁,z₁,F) →
      (∀ x y t, entry_sat_l(x,t,F) → entry_sat_l(y,t,F) → Formula.satisfies_extensionalEq_iff_eq(x,y)) →
      (pricesOver_sat_l(w,T,z,Q,H) → pricesOver_sat_l(w,T,z,A,H) →
        pathMap_sat_l(w,T,z,Q,H,T₁,z₁,Q₁,H₁,F) →
        (∀ x y, entry_sat_l(x,y,F) → x ∈ A → y ∈ A₁) →
        pathMap_sat_l(w,T,z,Q,A,T₁,z₁,Q₁,A₁,F)) ∧
      (pathMap_sat_l(w,T,z,Q,A,T₁,z₁,Q₁,A₁,F) → pricesOver_sat_l(w,T,z,Q,A) →
        pricesOver_sat_l(w,T₁,z₁,Q₁,A₁)) ∧
      ∀ Q₂ T₂ z₂ A₂ G K, BooleanZF.cba_sat_l(Q₂,T₂,z₂) →
        pathMap_sat_l(w,T,z,Q,A,T₁,z₁,Q₁,A₁,F) → pathMap_sat_l(w,T₁,z₁,Q₁,A₁,T₂,z₂,Q₂,A₂,G) →
        composite_sat_l(F,G,K) → pathMap_sat_l(w,T,z,Q,A,T₂,z₂,Q₂,A₂,K)⟫

include alg left mid sub big left' mid' in
theoremₛ prices_forward (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (live : ∃ p, M.mem p H ∧ p ≠ z) (move : PathMap_d pairs w T z Q A T' z' Q' A' F)
    (paid : PricesOver_d pairs w T z Q A) :
    PricesOver_d pairs w T' z' Q' A' := by
  intro D' V' b' C' S' c' f' dst
  obtain_dep ⟨D,V,b,C,S,c,f,src⟩ := order_pair Z alg left mid sub live
  obtain_dep ⟨L,I,_,_,face,sq⟩ := move _ _ _ _ _ _ _ _ _ _ _ _ _ _ src dst
  obtain ⟨od,oc,pr,hb,top,_⟩ := face
  exact fa_of_square Z od oc pr hb top enum onto (part_order Z big left'.1 dst.1.1)
    (part_order Z big mid'.1 dst.2.1.1) dst.2.2.1 dst.1.2.2.1 dst.1.2.2.2
    (paid _ _ _ _ _ _ _ src) sq

theoremₛ ambient_paths (enum : Nat → M.Domain) (onto : Function.Surjective enum) :
    AmbientPaths_d pairs := by
  intro w H T z Q A hw alg live left mid sub
  refine ⟨order_pair Z alg left mid sub live,prices_reflexive Z hw alg left enum onto,
    fun _ => path_identity Z hw alg left mid enum onto,prices_down Z alg left mid enum onto live,?_⟩
  intro H' T' z' Q' A' F big left' mid' sub' hom inj
  refine ⟨ambient_descent Z hw alg left mid big left' mid' hom inj enum onto,
    prices_forward Z alg left mid sub big left' mid' enum onto live,?_⟩
  obtain_dep ⟨p,hp,np⟩ := live
  obtain_dep ⟨q,hq,pq⟩ := hom.function.2.2 _ hp
  have nq : q ≠ z' := fun eq => np (inj _ _ _ (eq ▸ pq) hom.zero)
  intro Q₂ T₂ z₂ A₂ G K target
  exact path_composition Z hw big left' mid' sub' enum onto target ⟨q,hq,nq⟩

def ambientPaths : Sentence := ⟨ambientPaths_m,ambientPaths_m_freeClosed⟩

theoremₛ derives_ambientPaths : Derives ZFC ambientPaths := by
  apply Values.derive_on_countable_grounds
  intro N z enum onto η
  exact (ambientPaths_sat_l (kpair_interpretation_l N z.1 (KP.exists_pair (ZF.modelsKP
    (ZFC.models_zf_l z)))) z.1 (ZFC.models_zf_l z) η).mpr (ambient_paths z enum onto)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation

import Formalizations.UniversalNull.ColumnAction
import Formalizations.UniversalNull.FastOrder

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
open Forest Insertion
open RandomInput Prefix Support
variable (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (ord : Cond_order_d M B R B) (top : ∀ p, M.mem p B → ent p b R)
    (names : FactorNames_d M B R A T t) (pool : Name_pool_d M B A t W)
    (step : Two_step_d M B R B b A T W C S)
    (big : Cond_order_d M C S C) (reg : Forest.Regular_d M C S D V z)
    (alg : BooleanZF.Cba_d pairs D V z)

variable {Φ Ψ Λ : M.Domain}
variable {g₀ g₁ g₂ g₃ h₀ h₁ h₂ h₃ z₀ k₃ : M.Domain}
variable (base : BooleanZF.Cba_d pairs K L z₀) (grp : AutGroup_d M K L G)
    (act : Action_d pairs K L G E) (part : PositivePart_d M K L z₀ B R)
    (idle : IdleFibre_d pairs P B R b A T H)
variable (col : ColumnMap_d pairs K L z₀ D V z f j)
    (proj : ∀ x p, ent x p f ↔ M.mem x C ∧ ∃ s, KPair_d M x p s)
    (rd : TopReading_d pairs B R C D V z I J Φ)
    (same : ∀ p, M.mem p B → ∀ X, ent p X j ↔ ent p X Φ)

variable (I₀ : kpair_convention_l.Interpretation M) in
set_predicate RandomMark_d / randomMark_m (w B R b C H D V K L z₀ j I J Φ G E) in M using I₀ :=
  ⟪∃ F Ψ Q U, idleGroup_sat_l(B,R,b,C,H,D,V,G,F,Ψ) ∧
    Formula.satisfies_cardinalLessOrEqual_iff(F,G) ∧ autGroup_sat_l(D,V,F) ∧ action_sat_l(D,V,F,Q) ∧
    (∀ g h, entry_sat_l(g,h,Ψ) → ∀ p q X Y, entry_sat_l(p,q,g) → entry_sat_l(p,X,j) →
      entry_sat_l(q,Y,j) → entry_sat_l(X,Y,h)) ∧
    (∀ p X, entry_sat_l(p,X,j) → (p ∈ E ↔ X ∈ Q)) ∧
    (∀ u, u ∈ U ↔ u ∈ I ∧ ∃ Y ∈ Q, entry_sat_l(u,Y,Φ)) ∧
    (∀ u ∈ B, u ∈ U ↔ u ∈ E) ∧
    ∀ e X N, e ⊆ B → X ⊆ B → (∀ x ∈ K, x ∈ E → ¬ Formula.satisfies_extensionalEq_iff_eq(x,z₀) →
      x ∈ X) → fast_sat_l(w,B,e,X,R,N) → fast_sat_l(w,I,e,U,J,N)⟫

include hw py enum onto ord top names pool step big reg alg base grp act part idle col proj rd same in
theoremₛ random_mark (motion : FibreAut_d M B R A T H) :
    RandomMark_d pairs w B R b C H D V K L z₀ j I J Φ G E := by
  obtain_dep ⟨F,Ψ,Q,new,sz,group,fixed⟩ :=
    idle_group Z hw enum onto ord top names pool step big reg base grp act part idle motion
  obtainₛ U,cut := ⟪u ∈ I | ∃ Y ∈ Q, entry_sat_l(u,Y,Φ)⟫
  have quiet u (hu : M.mem u U) Y (uy : ent u Y Φ) : M.mem Y Q := by
    obtain_dep ⟨_,X,hx,ux⟩ := (cut u).mp hu
    exact (rd.2.1.1.2 u X Y ux uy) ▸ hx
  have agree u (hu : M.mem u B) : M.mem u U ↔ M.mem u E := by
    obtain_dep ⟨Y,_,uy⟩ := rd.2.1.2.2 u (rd.1 _ hu)
    rw [idle_fixed Z col proj act new fixed ((same _ hu _).mpr uy)]
    exact ⟨fun m => quiet _ m _ uy,fun m => (cut _).mpr ⟨rd.1 _ hu,Y,m,uy⟩⟩
  refine ⟨F,Ψ,Q,U,new,sz,group,fixed,fun _ _ gh _ _ _ _ pq px qy =>
    idle_column Z col proj act new gh pq px qy,fun _ _ px => idle_fixed Z col proj act new fixed px,
    cut,agree,?_⟩
  intro e X N sub lower good speed
  have reach := spread Z base act part (fun x hx => good x ((act.2.2.2.2 x).mp hx).1 hx)
  exact random_fast Z hw py enum onto ord top names pool step big reg alg rd
    (fun u hu => ((cut u).mp hu).1) reach (idle_lifts Z grp idle new fixed quiet) sub
      (fast_order rd.2.2.2.2.2.1 sub lower speed)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation

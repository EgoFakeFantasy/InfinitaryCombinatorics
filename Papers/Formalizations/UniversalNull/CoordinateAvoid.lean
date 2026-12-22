import Formalizations.UniversalNull.ProjectionAvoid
import Formalizations.UniversalNull.BooleanAvoid

/-! One-coordinate avoidance with any internally finite family of copies, allowing an independent side condition. -/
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

section
variable (Λ : kpair_convention_l.Interpretation M)

/- One chosen coordinate is read first. The remaining inputs are common full random
inputs on two sides. The second side reads v and all the other tested events. -/
set_predicate SplitInput_d / splitInput_m (w P A R o x v I i) in M using Λ :=
  ⟪∃ B L b K H z N T t W C S c f D V F E k Ψ Φ Δ Θ h X p q J U a g,
    booleanStage_sat_l(B,L) ∧ randomStage_sat_l(w,P,B,L,b,K,H,z,N,T,t,W,C,S,c,f,D,V,F,E,k,Ψ,Φ) ∧
    BooleanZF.cbh_sat_l(A,R,o,D,V,z,h) ∧
    (∀ r s d, entry_sat_l(r,d,h) → entry_sat_l(s,d,h) → Formula.satisfies_extensionalEq_iff_eq(r,s)) ∧
    entry_sat_l(x,X,h) ∧ sectionSource_sat_l(w,P,B,L,D,V,z,Φ,Ψ,Δ,X) ∧
    entry_sat_l(i,q,h) ∧ entry_sat_l(p,q,Φ) ∧ ¬ hasRectangle_sat_l(B,L,Δ,Θ,p) ∧
    BooleanZF.cba_sat_l(J,U,a) ∧ BooleanZF.cbh_sat_l(J,U,a,D,V,z,g) ∧
    (∀ j Y, entry_sat_l(j,Y,g) → sectionSource_sat_l(w,P,B,L,D,V,z,Φ,Ψ,Θ,Y)) ∧
    imageThrough_sat_l(h,g,v) ∧
    ∀ j ∈ I, ¬ Formula.satisfies_extensionalEq_iff_eq(j,i) → imageThrough_sat_l(h,g,j)⟫

set_predicate CoordinateAvoid_d / coordinateAvoid_m () bound in M using Λ :=
  ⟪∀ w P A R o x v I d, Formula.satisfies_isOmega_iff(w) → Formula.satisfies_isPowerSet_iff(P,w) →
    BooleanZF.cba_sat_l(A,R,o) → x ∈ A → v ∈ A → I ⊆ A → finite_sat_l(w,I) →
    BooleanZF.meet_sat_d(A,R,x,v,d) → ¬ Formula.satisfies_extensionalEq_iff_eq(d,o) →
    (∀ i ∈ I, splitInput_sat_l(w,P,A,R,o,x,v,I,i)) → finiteResidual_sat_l(A,R,o,x,v,I)⟫
end

theoremₛ coordinate_avoid (enum : Nat → M.Domain) (onto : Function.Surjective enum) :
    CoordinateAvoid_d pairs := by
  intro w P A R o x v I d hw py alg hx hv sub fi m nz splits
  apply boolean_avoid Z hw alg hx hv sub fi m nz
  intro i hi K₀ ki no y _ span r mr rn ri
  obtain_dep ⟨B,L,b,K,H,z,N,T,t,W,C,S,c,f,D,V,F,E,k,Ψ,Φ,Δ,Θ,h,X,p,q,J,U,a,g,
    bs,stage,phi,inj,xx,src,iq,pq,avoid,srcAlg,psi,target,side,rest⟩ := splits _ hi
  have st := stage
  obtain_dep ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,dst,_⟩ := st
  obtain_dep ⟨Y,j,yy,jy⟩ := span _ _ _ _ _ _ _ _ dst phi srcAlg psi side
    (fun j jk => rest _ (ki _ jk) (fun eq => no (eq ▸ jk)))
  obtain_dep ⟨d',_,rd⟩ := phi.function.2.2 _ mr.1
  have nd : d' ≠ z := fun eq => rn (inj _ _ _ rd (eq.symm ▸ phi.zero))
  have le := phi.toBh_d.mono_l pairs alg.toBoolean_d dst.toBoolean_d rd iq ri
  exact avoid (rectangle_in_column Z hw py stage enum onto bs src (target _ _ jy)
    (phi.meet _ _ _ _ _ _ xx yy rd mr) nd pq le)

def coordinateAvoid : Sentence := ⟨coordinateAvoid_m,coordinateAvoid_m_freeClosed⟩

theoremₛ derives_coordinateAvoid : Derives ZFC coordinateAvoid := by
  apply Values.derive_on_countable_grounds
  intro N z enum onto η
  exact (coordinateAvoid_sat_l (kpair_interpretation_l N z.1 (KP.exists_pair (ZF.modelsKP
    (ZFC.models_zf_l z)))) z.1 (ZFC.models_zf_l z) η).mpr (coordinate_avoid z enum onto)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation

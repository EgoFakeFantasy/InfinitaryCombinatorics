import Formalizations.UniversalNull.MountedFixed
import Formalizations.UniversalNull.PositiveCarrier

/-! The exact fixed algebra at the forest stage, over any prefix with the indicated positive presentation. -/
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
open Forest Insertion BooleanZF Support Prefix RandomInput

section
variable (Λ₀ : kpair_convention_l.Interpretation M)
set_predicate MountedAction_d / mountedAction_m (w P X F v L d A T C Y O g G Γ U) in M using Λ₀ :=
  ⟪(∀ p q, entry_sat_l(p,q,g) ↔ p ∈ v ∧ Formula.satisfies_extensionalEq_iff_eq(q,p)) ∧
    labelAction_sat_l(F,Y,O,G,Γ) ∧ Formula.satisfies_cardinalLessOrEqual_iff(G,w) ∧
    autGroup_sat_l(Y,O,G) ∧ action_sat_l(Y,O,G,U) ∧
    ∀ f h, entry_sat_l(f,h,Γ) ↔ f ∈ F ∧ mountedMove_sat_l(w,P,X,v,L,d,A,T,C,g,Y,O,f,h)⟫

set_predicate ForestFixed_d / forestFixed_m () bound in M using Λ₀ :=
  ⟪∀ w P X F, Formula.satisfies_isOmega_iff(w) → Formula.satisfies_isPowerSet_iff(P,w) →
    Formula.satisfies_isCartesianProduct_iff(X,w,P) → Prefix.family_sat_l(w,P,X,F) →
    Formula.satisfies_cardinalLessOrEqual_iff(F,w) ∧ ∃ D, autGroup_sat_l(X,D,F) ∧
    ∀ K₀ L₀ z₀ v L d s G R b A T t U C K f Y O z e J h j i,
      BooleanZF.cba_sat_l(K₀,L₀,z₀) → positiveCarrier_sat_l(K₀,L₀,z₀,v,L,d) →
      (∀ a ∈ s, entry_sat_l(a,b,R)) → forestNames_sat_l(w,s,G,R,b,v,L,d,A,T,t) →
      name_pool_sat_l(v,A,t,U) → two_step_sat_l(v,L,v,d,A,T,U,C,K) → cond_order_sat_l(C,K,C) →
      Insertion.projection_sat_l(C,K,v,L,f) → (∀ x p, entry_sat_l(x,p,f) ↔ x ∈ C ∧ ∃ r, kpair_sat_l(x,p,r)) →
      Forest.regular_sat_l(C,K,Y,O,z) → positivePart_sat_l(Y,O,z,e,J) →
      columnMap_sat_l(K₀,L₀,z₀,Y,O,z,f,h) → projectSection_sat_l(e,J,v,L,j,i) →
      (∀ p x, entry_sat_l(p,x,i) ↔ p ∈ v ∧ entry_sat_l(p,x,h)) →
      ∃ g G' Γ Z₀, MountedAction_d(w,P,X,F,v,L,d,A,T,C,Y,O,g,G',Γ,Z₀) ∧
        (∀ E, E ∈ Z₀ ↔ ∃ p, entry_sat_l(p,E,h)) ∧
        ∀ E ∈ e, E ∈ Z₀ ↔ ∃ p, entry_sat_l(p,E,i)⟫
end

theoremₛ forest_fixed (enum : Nat → M.Domain) (onto : Function.Surjective enum) :
    ForestFixed_d pairs := by
  intro w P X F hw py prodX fam
  have small := count_maps Z hw prodX (F := F) (fun f => (fam f).mp)
  obtain_dep ⟨D,grp⟩ := spatial_group Z hw py prodX fam
  refine ⟨small,D,grp,?_⟩
  intro K₀ L₀ z₀ v L d s G R b A T t U C K f Y O z e J h j i
    start base high names pool step dst raw coord reg pos col leg inc
  have ord := part_order Z start (fun _ h => h) base.1
  obtain_dep ⟨g,_,id⟩ := aut_id_l zf v L v
  obtain_dep ⟨G',Γ,act,cnt,read⟩ := forest_representation Z hw py ord base.2.2.1 base.2.2.2
    names enum onto prodX id pool step dst reg fam
  obtain_dep ⟨Z₀,fixed⟩ := label_fixed Z grp act
  have eq := fun E he => mounted_fixed Z hw py ord base.2.2.1 base.2.2.2 names enum onto
    prodX id pool step dst reg fam act read high base.1 pos raw coord col leg inc fixed (E := E) he
  refine ⟨g,G',Γ,Z₀,⟨id,act,CantorMass.trans Z cnt small,label_group Z grp act,fixed,read⟩,?_,eq⟩
  intro E
  refine ⟨fun hE => ?_,fun ⟨_,pq⟩ => prefix_column_fixed Z id step act read coord col fixed pq⟩
  by_cases bot : E = z
  · exact ⟨z₀,bot.symm ▸ col.2.1⟩
  obtain_dep ⟨p,pe⟩ := (eq E ((pos.1 _).mpr ⟨((fixed.2.2.2.2 _).mp hE).1,bot⟩)).mp hE
  exact ⟨p,((inc _ _).mp pe).2⟩

def forestFixed : Sentence := ⟨forestFixed_m,forestFixed_m_freeClosed⟩

theoremₛ derives_forestFixed : Derives ZFC forestFixed := by
  apply Values.derive_on_countable_grounds
  intro N z enum onto η
  exact (forestFixed_sat_l (kpair_interpretation_l N z.1 (KP.exists_pair (ZF.modelsKP
    (ZFC.models_zf_l z)))) z.1 (ZFC.models_zf_l z) η).mpr (forest_fixed z enum onto)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation

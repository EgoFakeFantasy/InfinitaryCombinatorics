import Formalizations.UniversalNull.FastRectangle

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
open Support Insertion Compression

section
variable (J₀ : kpair_convention_l.Interpretation M)
set_predicate FastSource_d / fastSource_m (w A R z G U e C B E X) in M using J₀ :=
  ⟪old_sat_l(A,R,z,B) ∧ (∀ x ∈ B, ∀ y, moves_sat_l(G,x,y) → y ∈ B) ∧
    (∀ x, x ∈ E ↔ x ∈ B ∧ ¬ Formula.satisfies_extensionalEq_iff_eq(x,z)) ∧
    (∀ x ∈ B, x ∈ U → ¬ Formula.satisfies_extensionalEq_iff_eq(x,z) → x ∈ X) ∧
    fast_sat_l(w,E,e,X,R,C)⟫

set_predicate FastPreservation_d / fastPreservation_m () bound in M using J₀ :=
  ⟪∀ w A R z G U e C f V, Formula.satisfies_isOmega_iff(w) →
    BooleanZF.cba_sat_l(A,R,z) → action_sat_l(A,R,G,U) → e ⊆ A →
    (∀ x, x ∈ f ↔ x ∈ A ∧ ¬ Formula.satisfies_extensionalEq_iff_eq(x,z)) → V ⊆ U →
    (∀ p ∈ f, ∃ B E X, FastSource_d(w,A,R,z,G,U,e,C,B,E,X) ∧
      ∃ q ∈ B, ∃ v ∈ U, ∃ d, BooleanZF.meet_sat_d(A,R,q,v,d) ∧
        ¬ Formula.satisfies_extensionalEq_iff_eq(d,z) ∧ entry_sat_l(d,p,R)) →
    fast_sat_l(w,f,e,V,R,C)⟫
end

theoremₛ fast_preservation : FastPreservation_d pairs := by
  intro w A R z G U e C f V hw alg act sub top fixed rect H l hl p hp
  by_cases bad : ∃ r, M.mem r f ∧ ent r p R ∧ Failure_d M w f V R H r
  · obtain_dep ⟨r,hr,rp,no⟩ := bad
    exact ⟨r,hr,rp,.inl no⟩
  obtain_dep ⟨B,E,X,⟨old,stable,previous,lower,speed⟩,q,hq,v,hv,d,cut,nd,dp⟩ := rect p hp
  obtain_dep ⟨y,hy,relay⟩ := rectangle_replies Z alg act old stable top fixed previous lower
    (w := w) (H := H) hp hq hv cut nd dp (by
      intro r hr rp i hi
      apply Classical.byContradiction
      intro no
      exact bad ⟨r,hr,rp,i,hi,fun s hs sr n hn ans => no ⟨s,hs,sr,n,hn,ans⟩⟩)
  obtain_dep ⟨r,hr,rp,yes⟩ := fast_lift Z hw hy speed relay (fun r hr s hs q hq =>
    alg.order.trans r s q ((top r).mp hr).1 (old.1 s ((previous s).mp hs).1) (sub q hq)) hl
  exact ⟨r,hr,rp,.inr yes⟩

include hw in
/-- For a direct limit a dense family of old positive conditions suffices.
The source algebra can vary with p. -/
theoremₛ fast_limit (alg : BooleanZF.Cba_d pairs A R z) (act : Action_d pairs A R G U)
    (sub : M.MemberSubset e A) (top : ∀ x, M.mem x f ↔ M.mem x A ∧ x ≠ z)
    (fixed : M.MemberSubset V U)
    (dense : ∀ p, M.mem p f → ∃ B E X, FastSource_d pairs w A R z G U e C B E X ∧
      ∃ q, M.mem q E ∧ ent q p R) : Fast_d M w f e V R C := by
  apply fast_preservation Z w A R z G U e C f V hw alg act sub top fixed
  intro p hp
  obtain_dep ⟨B,E,X,src,q,hq,qp⟩ := dense p hp
  obtain_dep ⟨qb,nq⟩ := (src.2.2.1 q).mp hq
  have qa := src.1.1 q qb
  obtain_dep ⟨v,hv,_,least⟩ := orbit_projection Z alg act qa
  have qv := (least v hv).mp (alg.order.refl v ((act.2.2.2.2 v).mp hv).1)
  refine ⟨B,E,X,src,q,qb,v,hv,q,⟨qa,?_⟩,nq,qp⟩
  exact fun t ht => ⟨fun tq => ⟨tq,alg.order.trans t q v ht qa
    ((act.2.2.2.2 v).mp hv).1 tq qv⟩,And.left⟩

def fastPreservation : Sentence := ⟨fastPreservation_m,fastPreservation_m_freeClosed⟩

theoremₛ derives_fastPreservation : Derives ZFC fastPreservation := by
  apply FirstOrderSemantics.complete_l Values.extensionality
  intro N z
  rw [Structure.satisfiesSentence_iff]
  exact fun f => (fastPreservation_sat_l (pairing z) z.1 (⟨Fin.elim0,f⟩ : Env N 0)).mpr
    (fast_preservation z)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation

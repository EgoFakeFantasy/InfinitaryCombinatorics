import Formalizations.UniversalNull.ColumnHom
import Formalizations.UniversalNull.CohenSymmetric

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
open Forest RandomInput Insertion
variable {Φ Ψ Λ Φ' Ψ' Λ' Z₀ Z₁ : M.Domain}
open Support Compression
variable (base : BooleanZF.Cba_d pairs K L o)
    (part : PositivePart_d M K L o D V)

include base part in
theoremₛ positive_column (completed : Completed_d pairs C D V f z A R X) :
    ∃ F, BooleanZF.Cbh_d pairs K L o A R z F ∧
      (∀ x y t, ent x t F → ent y t F → x = y) ∧
      (∀ y, M.mem y X ↔ ∃ x, ent x y F) ∧ Old_d pairs A R z X := by
  obtain_dep ⟨P,Q,H,src,alg,emb⟩ := completed
  obtain_dep ⟨Ψ,iso,_,ord⟩ := identify_part Z base part src
  have first := base.order_iso_l pairs alg.toBoolean_d iso
    (fun _ _ _ _ u v => (ord _ _ _ _ u v).symm)
  obtain_dep ⟨F,ff,comp⟩ := compose_graph Z first emb.1
  refine ⟨F,compose_complete Z first emb.1 comp ff,fun _ _ _ =>
    compose_mono comp iso.1.2 emb.2.2.1,?_,emb.2.2.2.2.2⟩
  intro y
  refine (emb.2.2.2.1 y).trans ⟨?_,?_⟩
  · rintro ⟨t,ty⟩
    obtain_dep ⟨x,_,xt⟩ := iso.2 _ (emb.1.function.input_mem_of_pairMember ty)
    exact ⟨x,(comp _ _).mpr ⟨t,xt,ty⟩⟩
  rintro ⟨x,xy⟩
  obtain_dep ⟨t,_,ty⟩ := (comp _ _).mp xy
  exact ⟨t,ty⟩

variable (I₀ : kpair_convention_l.Interpretation M) in
set_predicate CohenVertex_d / cohenVertex_m (w T K L o A R z X G F e d) in M using I₀ :=
  ⟪BooleanZF.cba_sat_l(A,R,z) ∧ BooleanZF.cbh_sat_l(K,L,o,A,R,z,F) ∧
    (∀ x y t, entry_sat_l(x,t,F) → entry_sat_l(y,t,F) → Formula.satisfies_extensionalEq_iff_eq(x,y)) ∧
    (∀ y, y ∈ X ↔ ∃ x, entry_sat_l(x,y,F)) ∧ old_sat_l(A,R,z,X) ∧
    Formula.satisfies_cardinalLessOrEqual_iff(G,w) ∧ autGroup_sat_l(A,R,G) ∧ action_sat_l(A,R,G,X) ∧
    (∀ x, x ∈ e ↔ x ∈ A ∧ ¬ Formula.satisfies_extensionalEq_iff_eq(x,z)) ∧
    (∀ x, x ∈ d ↔ x ∈ X ∧ ¬ Formula.satisfies_extensionalEq_iff_eq(x,z)) ∧
    (∃ N, total_sat_l(w,e,R,N) ∧ fast_sat_l(w,e,e,d,R,N)) ∧
    ∀ H, ∃ W, paid_sat_l(w,T,e,R,W) ∧ ∀ α, ∃ J,
      earns_sat_l(w,T,d,e,R,H,W,α,J) ∧ fast_sat_l(w,e,e,d,R,J)⟫

include hw base part in
theoremₛ cohen_vertex (hp : M.mem p D) (st : card T w) (ne : ∃ c, M.mem c T) :
    ∃ A R z X G F e d Y J C S f g U, CohenVertex_d pairs w T K L o A R z X G F e d ∧
      card Y w ∧ OrdinaryAlgebra_d pairs D V Y J C S f g A R z X U := by
  have ord := part_order Z base (fun _ h => h) part
  obtain_dep ⟨_,Y,J,C,S,f,g,A,R,z,X,U,e,d,_,G,_,_,sz,_,_,product,top,low,_,
    size,grp,action,total,marks⟩ := cohen_symmetric Z w T D V hw st ne ord ⟨p,hp⟩
  have grid := product
  obtain ⟨_,_,_,_,_,_,alg,first,_⟩ := product
  obtain_dep ⟨F,hom,inj,image,old⟩ := positive_column Z base part first
  exact ⟨A,R,z,X,G,F,e,d,Y,J,C,S,f,g,U,⟨alg,hom,inj,image,old,size,grp,action,top,low,
    total,marks⟩,sz,grid⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation

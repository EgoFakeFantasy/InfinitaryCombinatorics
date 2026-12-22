import Formalizations.UniversalNull.LegalRun
import Formalizations.UniversalNull.CompletedLeg

/-! Histories of actual arrows. The predicate C is tested only on the full initial segment at each nonzero limit. Neither global uniqueness of arrows nor closure of arbitrary decreasing chains is assumed. -/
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
open YesMetaZFC.SetTheory.Combinatorics
variable {θ θ₀ θ₁ Δ : M.Domain}
variable (reg : M.IsRegularCardinal pairs k) (ak : M.mem a k)
open Insertion
variable {i₀ i₁ i₂ Γ Θ Φ Ψ Ω Λ : M.Domain}

section
variable (M : Structure.{u})

set_predicate DiagramMap_d / diagramMap_m (E i j f) in M :=
  ⟪∃ p, kpair_sat_l(p,i,j) ∧ entry_sat_l(p,f,E)⟫

set_predicate RunAt_d / runAt_m (s i e G) in M :=
  ⟪∃ y, entry_sat_l(i,y,s) ∧ kpair_sat_l(y,e,G)⟫

set_predicate RowTriangle_d / rowTriangle_m (j G f F) in M :=
  ⟪∀ l ∈ j, ∀ g h, entry_sat_l(l,g,G) → entry_sat_l(l,h,F) → composite_sat_l(g,f,h)⟫

set_predicate FacesInto_d / facesInto_m (θ s E e F) in M :=
  ⟪∀ j ∈ θ, ∃ i G f, RunAt_d(s,j,i,G) ∧ entry_sat_l(j,f,F) ∧
    DiagramMap_d(E,i,e,f) ∧ RowTriangle_d(j,G,f,F)⟫
end

section
variable (I₀ : kpair_convention_l.Interpretation M)
set_predicate DiagramCone_d / diagramCone_m (I D E C θ s x) in M using I₀ :=
  ⟪(∃ e ∈ I, ∃ F, kpair_sat_l(x,e,F) ∧ Formula.satisfies_isFunctionFromTo_iff(F,θ,D) ∧
    facesInto_sat_l(θ,s,E,e,F)) ∧
    (Formula.satisfies_isLimitOrdinal_iff(θ) → entry_sat_l(s,x,C))⟫

set_predicate DiagramRun_d / diagramRun_m (I D E C θ s) in M using I₀ :=
  ⟪Formula.satisfies_isSequenceOfLength_iff(s,θ) ∧ ∀ j x, entry_sat_l(j,x,s) →
    ∃ t, Formula.satisfies_isRestriction_iff(t,s,j) ∧ DiagramCone_d(I,D,E,C,j,t,x)⟫
end

theoremₛ faces_read (seq : M.IsSequenceOfLength pairs s θ) (faces : FacesInto_d M θ s E e F)
    (hj : M.mem j θ) (vertex : RunAt_d M s j i G) :
    ∃ f, ent j f F ∧ DiagramMap_d M E i e f ∧ RowTriangle_d M j G f F := by
  obtain_dep ⟨x,jx,xp⟩ := vertex
  obtain_dep ⟨i',G',f,⟨y,jy,yp⟩,jf,edge,tri⟩ := faces _ hj
  obtain rfl := seq.2.1.2 _ _ _ jx jy
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M xp yp
  exact ⟨f,jf,edge,tri⟩

theoremₛ cone_at (line : DiagramRun_d pairs I D E C θ s) (vj : RunAt_d M s j e F) :
    M.mem e I ∧ fn F j D ∧ FacesInto_d M j s E e F := by
  obtain_dep ⟨x,jx,xp⟩ := vj
  obtain_dep ⟨t,res,⟨a,ha,G,xg,fg,faces⟩,_⟩ := line.2 _ _ jx
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M xp xg
  refine ⟨ha,fg,?_⟩
  intro l lj
  obtain_dep ⟨i,H,f,⟨y,ly,yp⟩,lf,edge,tri⟩ := faces l lj
  exact ⟨i,H,f,⟨y,((res.2 l y).mp ly).2,yp⟩,lf,edge,tri⟩

theoremₛ run_vertex (line : DiagramRun_d pairs I D E C θ s) (hj : M.mem j θ) :
    ∃ e F, RunAt_d M s j e F ∧ M.mem e I ∧ fn F j D ∧ FacesInto_d M j s E e F := by
  obtain_dep ⟨x,jx⟩ := (line.1.2.2 j).mp hj
  obtain_dep ⟨_,_,⟨e,_,F,xp,_⟩,_⟩ := line.2 _ _ jx
  exact ⟨e,F,⟨x,jx,xp⟩,cone_at Z line ⟨x,jx,xp⟩⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation

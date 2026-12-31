import Formalizations.UniversalNull.BooleanFibres
import Formalizations.UniversalNull.StageValues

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
variable {Φ Ψ Λ Φ' Ψ' Λ' Z₀ Z₁ : M.Domain}
variable (inh : ∀ i, M.mem i I → ∃ x, M.mem x a ∧ ent i x J)
    (domain : ∀ p, M.mem p B ↔ ∃ i, M.mem i I ∧ ∃ x, M.mem x a ∧ ent i x J ∧ KPair_d M p i x)
variable (bij : M.IsSetBijectionFromTo pairs K I D)
    (hit : ∀ i d, ent i d K ↔ M.mem i I ∧ StageIndex_d M d B i)
variable (readV : ∀ i v p q x y, ent i v O → M.mem p B → M.mem q B →
      KPair_d M p i x → KPair_d M q i y → (ent p q V ↔ ent x y v))
    (readN : ∀ i h p x, ent i h H → M.mem p B → KPair_d M p i x →
      ∀ r, ent p r N ↔ M.mem r c ∧ ent x r h)
    (id' : ent i d K) (je : ent j e K)

section
variable (I₀ : kpair_convention_l.Interpretation M)

/-- The local numbering only concerns positive elements. An element may
    have several persistent ordinal names, stored in h. -/
set_predicate StageAlgebra_d / stageAlgebra_m (a J O H i A T z g h) in M using I₀ :=
  ⟪BooleanZF.cba_sat_l(A,T,z) ∧ entry_sat_l(i,h,H) ∧ ∃ E v,
    entry_sat_l(i,v,O) ∧ (∀ x, x ∈ E ↔ x ∈ a ∧ entry_sat_l(i,x,J)) ∧
    taggedTop_sat_l(E,v,A,T,z,g)⟫

set_predicate StageArrow_d / stageArrow_m (a J O H i j) in M using I₀ :=
  ⟪∃ X T z g h Y L o f l F, StageAlgebra_d(a,J,O,H,i,X,T,z,g,h) ∧
    StageAlgebra_d(a,J,O,H,j,Y,L,o,f,l) ∧ BooleanZF.cbh_sat_l(X,T,z,Y,L,o,F) ∧
    (∀ x y t, entry_sat_l(x,t,F) → entry_sat_l(y,t,F) → Formula.satisfies_extensionalEq_iff_eq(x,y)) ∧
    (∀ p x y q, entry_sat_l(p,x,g) → entry_sat_l(x,y,F) → entry_sat_l(q,y,f) →
      ∀ r, entry_sat_l(p,r,h) → entry_sat_l(q,r,l))⟫
end

include domain hit readV id' in
theoremₛ present_stage (stage : StageAlgebra_d pairs a J O H i A T z g h) :
    ∃ Φ, TaggedTop_d pairs d V A T z Φ ∧
      ∀ p X, ent p X Φ ↔ M.mem p d ∧ ∃ x, KPair_d M p i x ∧ ent x X g := by
  obtain_dep ⟨_,_,E,v,iv,active,tag⟩ := stage
  exact index_tag Z domain hit id' active (fun _ _ _ _ => readV _ _ _ _ _ _ iv) tag

include domain hit readV readN id' je in
theoremₛ present_arrow (step : StageArrow_d pairs a J O H i j) :
    ∃ X T z Y L o Φ Ψ F, BooleanZF.Cba_d pairs X T z ∧ BooleanZF.Cba_d pairs Y L o ∧
      TaggedTop_d pairs d V X T z Φ ∧ TaggedTop_d pairs e V Y L o Ψ ∧
      BooleanZF.Cbh_d pairs X T z Y L o F ∧
      (∀ x y t, ent x t F → ent y t F → x = y) ∧ PreservesNames_d M N Φ Ψ F := by
  obtain_dep ⟨X,T,z,g,h,Y,L,o,f,l,F,src,dst,hom,inj,keep⟩ := step
  obtain_dep ⟨Φ,left,old⟩ := present_stage Z domain hit readV id' src
  obtain_dep ⟨Ψ,right,new⟩ := present_stage Z domain hit readV je dst
  refine ⟨X,T,z,Y,L,o,Φ,Ψ,F,src.1,dst.1,left,right,hom,inj,?_⟩
  intro p x y q px xy qy r pr
  obtain_dep ⟨hp,s,ps,sx⟩ := (old _ _).mp px
  obtain_dep ⟨hq,t,qt,ty⟩ := (new _ _).mp qy
  obtain ⟨hr,sr⟩ := (readN _ _ _ _ src.2.1 ((indexed_point hit id' ps).mp hp) ps _).mp pr
  exact (readN _ _ _ _ dst.2.1 ((indexed_point hit je qt).mp hq) qt _).mpr
    ⟨hr,keep _ _ _ _ sx xy ty r sr⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation

import Formalizations.UniversalNull.ColumnLabels
import Formalizations.UniversalNull.IdleGroup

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
open Support
variable {z₀ z₁ Φ Ψ Λ : M.Domain}
variable (base : BooleanZF.Cba_d pairs K L z₀) (part : PositivePart_d M K L z₀ B R)
    (src : Regular_d M B R A T z) (pr : Projection_d pairs C S B R f)
    (reg : Regular_d M C S D V z)
variable (col : ColumnMap_d pairs K L z₀ D V z f j)
    (proj : ∀ x p, ent x p f ↔ M.mem x C ∧ ∃ s, KPair_d M x p s)
variable (grp : AutGroup_d M K L G) (act : Action_d pairs K L G E)
    (new : IdleGroup_d pairs B R b C H D V G F Ψ)
    (fixed : Action_d pairs D V F Q)

include col proj act new in
theoremₛ idle_column (gh : ent g h Ψ) (pq : ent p q g)
    (px : ent p X j) (qy : ent q Y j) : ent X Y h := by
  obtain_dep ⟨hg,k,_,_,rev,diag⟩ := (new.2.2 _ _).mp gh
  refine (diag.2.2 X Y).mpr ⟨col.1.1.output_mem_of_pairMember px,
    col.1.1.output_mem_of_pairMember qy,?_⟩
  rintro u v ⟨hu,hv,r,s,t,l,m,ur,vt,rt,_⟩
  have tr := ((rev r t).mp rt).2
  exact (col.2.2.2 _ _ qy _ _ ((proj _ _).mpr ⟨hu,s,ur⟩)).trans
    (((act.1 _ hg).2 _ _ _ _ tr pq).symm.trans
      (col.2.2.2 _ _ px _ _ ((proj _ _).mpr ⟨hv,l,vt⟩)).symm)

include col proj act new fixed in
theoremₛ idle_fixed (px : ent p X j) : M.mem p E ↔ M.mem X Q := by
  rw [act.2.2.2.2 _,fixed.2.2.2.2 _,and_iff_right (col.1.1.input_mem_of_pairMember px),
    and_iff_right (col.1.1.output_mem_of_pairMember px)]
  constructor
  · intro fix h hh
    obtain_dep ⟨g,gh⟩ := (new.2.1 _).mp hh
    exact idle_column Z col proj act new gh (fix g (new.1.input_mem_of_pairMember gh)) px px
  intro fix g hg
  obtain_dep ⟨h,hh,gh⟩ := new.1.2.2 g hg
  obtain_dep ⟨q,hq,pq⟩ := (act.1 g hg).1.1.1.2.2 p (col.1.1.input_mem_of_pairMember px)
  obtain_dep ⟨Y,_,qy⟩ := col.1.1.2.2 q hq
  have eq := (fixed.1 _ hh).1.1.1.1.2 X Y X (idle_column Z col proj act new gh pq px qy) (fix _ hh)
  have qp := col.1.2 q p X (eq ▸ qy) px
  exact qp ▸ pq

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation

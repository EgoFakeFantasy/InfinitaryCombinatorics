import Formalizations.UniversalNull.LabelExtension
import Formalizations.UniversalNull.CompleteImage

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

variable (I₀ : kpair_convention_l.Interpretation M) in
set_predicate ColumnMap_d / columnMap_m (K L z₀ D V z f j) in M using I₀ :=
  ⟪Formula.satisfies_isInjectionFromTo_iff(j,K,D) ∧ entry_sat_l(z₀,z,j) ∧
    (∀ p q X Y, entry_sat_l(p,X,j) → entry_sat_l(q,Y,j) →
      (entry_sat_l(p,q,L) ↔ entry_sat_l(X,Y,V))) ∧
    ∀ p X, entry_sat_l(p,X,j) → ∀ c q, entry_sat_l(c,q,f) → (c ∈ X ↔ entry_sat_l(q,p,L))⟫

include base part pr reg src in
theoremₛ column_map (emb : Embedding_d pairs C f A T z D V F Y) :
    ∃ j, ColumnMap_d pairs K L z₀ D V z f j := by
  obtain_dep ⟨Ψ,iso,read,_⟩ := identify_part Z base part src
  obtainₛ j,fj,rule := ⟪F ∘ Ψ⟫ via iso.1.1, emb.1.function
  have entry p X (px : ent p X j) c q (cq : ent c q f) : M.mem c X ↔ ent q p L := by
    obtain_dep ⟨_,U,pu,ux⟩ := (rule _ _).mp px
    exact (read_pull Z pr (((emb.2.1 _ _).mp ux).2) cq).trans
      ((((read _ _).mp pu).2 q).trans (and_iff_right (pr.1.output_mem_of_pairMember cq)))
  have sub p X (px : ent p X j) := ((reg.1 X).mp (fj.output_mem_of_pairMember px)).1
  have order p q X Y (px : ent p X j) (qy : ent q Y j) : ent p q L ↔ ent X Y V := by
    have hp := fj.input_mem_of_pairMember px
    have hq := fj.input_mem_of_pairMember qy
    constructor
    · intro pq
      refine (reg.2.2 _ _).mpr ⟨fj.output_mem_of_pairMember px,fj.output_mem_of_pairMember qy,?_⟩
      intro c cx
      obtain_dep ⟨r,hr,cr⟩ := pr.1.2.2 c (sub p X px c cx).1
      exact (entry q Y qy c r cr).mpr (base.order.trans _ _ _ ((part.1 _).mp hr).1 hp hq
        ((entry p X px c r cr).mp cx) pq)
    intro le
    by_cases n : p = z₀
    · exact n.symm ▸ base.bot_le q hq
    obtain_dep ⟨c,_,cp⟩ := pr.2.1 p ((part.1 p).mpr ⟨hp,n⟩)
    exact (entry q Y qy c p cp).mp (((reg.2.2 _ _).mp le).2.2 c
      ((entry p X px c p cp).mpr (base.order.refl p hp)))
  refine ⟨j,⟨fj,?_⟩,?_,order,entry⟩
  · intro p q X px qx
    have le := (reg.2.2 _ _).mpr ⟨fj.output_mem_of_pairMember px,fj.output_mem_of_pairMember px,
      fun _ h => h⟩
    exact base.order.antisymm p q (fj.input_mem_of_pairMember px) (fj.input_mem_of_pairMember qx)
      ((order _ _ _ _ px qx).mpr le) ((order _ _ _ _ qx px).mpr le)
  obtain_dep ⟨X,_,zx⟩ := fj.2.2 z₀ base.bot_mem
  suffices eq : X = z from eq ▸ zx
  apply Z.1.eq_of_same_members
  intro c
  refine ⟨fun cx => ?_,fun h => (reg.2.1 _ h).elim⟩
  obtain_dep ⟨p,hp,cp⟩ := pr.1.2.2 c (sub _ _ zx _ cx).1
  obtain ⟨hk,n⟩ := (part.1 _).mp hp
  exact (n (base.order.antisymm _ _ hk base.bot_mem ((entry _ _ zx _ _ cp).mp cx)
    (base.bot_le p hk))).elim

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation

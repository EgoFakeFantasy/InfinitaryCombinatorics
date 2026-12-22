import Formalizations.UniversalNull.CompletionPoints
import Formalizations.UniversalNull.ColumnRange
import Formalizations.UniversalNull.CutAdjoints
import Formalizations.UniversalNull.FaDenseUpper

/-! A priced quotient is still priced on the Boolean completion, along the canonical inclusion. -/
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
open Forest Insertion Samples BooleanZF Compression Support
variable (base : Cba_d pairs K L o) (part : PositivePart_d M K L o D V)
    (oc : Cond_order_d M C S C) (pr : Projection_d pairs C S D V f)
    (reg : Regular_d M C S A R z) (alg : Cba_d pairs A R z)
    (col : ColumnMap_d pairs K L o A R z f F)
    (completed : Completed_d pairs C D V f z A R X)
    (stage : OpenPart_d pairs C S A R z U T h)
    (pg : Projection_d pairs U T D V g) (sec : Section_d pairs U T D V g I)
    (read : ∀ x y, ent x y I ↔ M.mem x D ∧ ent x y F)

include base pr col stage pg sec read in
theoremₛ principal_projection (lo : PositiveCarrier_d pairs K L o D V b) :
    Composite_d M h g f := by
  have fh := stage.2.2.2.1
  have eq p x i j (px : ent p x h) (pi : ent p i f) (xj : ent x j g) : i = j := by
    have hi := pr.1.output_mem_of_pairMember pi
    have hx := fh.output_mem_of_pairMember px
    refine cut_equal Z lo base hi (pg.1.output_mem_of_pairMember xj) ?_
    intro d hd
    obtain_dep ⟨y,hy,dy⟩ := sec.1.2.2 _ hd
    have dy' := ((read _ _).mp dy).2
    exact ((lo.1.2 _ _).trans (and_iff_right hi)).trans ((and_iff_right hd).trans
      ((col.2.2.2 _ _ dy' _ _ pi).symm.trans
        ((open_part_le Z stage px (col.1.1.output_mem_of_pairMember dy')).symm.trans
          (((stage.2.2.1.2 _ _).trans ((and_iff_right hx).trans (and_iff_right hy))).symm.trans
            (sec.2.2 _ _ _ _ xj dy)))))
  intro p i
  constructor
  · intro pi
    obtain_dep ⟨x,hx,px⟩ := fh.2.2 _ (pr.1.input_mem_of_pairMember pi)
    obtain_dep ⟨j,_,xj⟩ := pg.1.2.2 _ hx
    exact ⟨x,px,(eq _ _ _ _ px pi xj).symm ▸ xj⟩
  rintro ⟨x,px,xi⟩
  obtain_dep ⟨j,_,pj⟩ := pr.1.2.2 _ (fh.input_mem_of_pairMember px)
  exact eq _ _ _ _ px pj xi ▸ pj

include base oc pr reg alg completed in
theoremₛ column_cost (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (lo : PositiveCarrier_d pairs K L o D V b) (hi : PositivePart_d M A R z U T)
    (paid : Fa_d pairs w D V b C S f) :
    ∃ F g I, Cbh_d pairs K L o A R z F ∧ (∀ x y t, ent x t F → ent y t F → x = y) ∧
      (∀ y, M.mem y X ↔ ∃ x, ent x y F) ∧ Old_d pairs A R z X ∧
      ProjectSection_d pairs U T D V g I ∧ (∀ x y, ent x y I ↔ M.mem x D ∧ ent x y F) ∧
      Fa_d pairs w D V b U T g := by
  have od := part_order Z base (fun _ h => h) lo.1
  obtain_dep ⟨h,st,dm⟩ := completion_points Z oc reg alg hi
  obtain_dep ⟨F,g,I,cl,hom,_,proj,s,law⟩ := completed_column Z base lo.1 st oc pr
  have co := principal_projection Z base pr cl st proj s law lo
  have img := column_range Z base lo.1 pr reg cl completed
  obtain_dep ⟨_,_,_,_,_,emb⟩ := completed
  exact ⟨F,g,I,hom,cl.1.2,img,emb.2.2.2.2.2,⟨proj,s⟩,law,
    (fa_dense_upper Z od oc pr lo.2.2.1 lo.2.2.2 (open_part_order Z st) proj dm
      st.2.2.2.1 co enum onto).mp paid⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation

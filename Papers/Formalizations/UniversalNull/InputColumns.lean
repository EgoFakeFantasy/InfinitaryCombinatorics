import Formalizations.UniversalNull.IdleGenerators

/-! On positive conditions the complete column map agrees with the stage's principal columns. -/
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

variable (base : BooleanZF.Cba_d pairs K L o) (part : PositivePart_d M K L o B R)
    (stage : RandomStage_d pairs w P B R b X Y z A T t W C S c f D V g J k l v)
    (col : ColumnMap_d pairs K L o D V z f j)

include base part stage col in
theoremₛ principal_input_column (pb : M.mem p B) (px : ent p x j) : ent p x v := by
  obtain_dep ⟨_,_,_,src,_,_,_,_,_,_,_,_,_,pr,_,reg,_,emb,_,_,_,_,read⟩ := stage
  have pk := ((part.1 _).mp pb).1
  obtainₛ U,cut := ⟪q ∈ B | entry_sat_l(q,p,L)⟫
  have op := principal_part Z base part pk cut
  have rp : Rpr_d B R B p U := by
    refine ⟨op,(cut _).mpr ⟨pb,base.order.refl p pk⟩,?_⟩
    intro W ow pw q qu
    obtain ⟨qb,qp⟩ := (cut _).mp qu
    exact ow.2.1 _ _ pb ⟨qb,Insertion.proper Z qb,(part.2 _ _).mpr ⟨qb,pb,qp⟩⟩ pw
  obtain_dep ⟨Y',hy,uy⟩ := emb.1.function.2.2 U ((src.1 _).mpr op)
  have same r (hr : M.mem r C) : M.mem r x ↔ M.mem r Y' := by
    obtain_dep ⟨q,hq,rq⟩ := pr.1.2.2 _ hr
    have pull := read_pull Z pr (((emb.2.1 _ _).mp uy).2) rq
    exact (col.2.2.2 _ _ px _ _ rq).trans
      (((cut q).trans (and_iff_right hq)).symm.trans pull.symm)
  have hx := col.1.1.output_mem_of_pairMember px
  have eq : x = Y' := Z.1.eq_of_same_members _ _ fun r =>
    ⟨fun h => (same _ ((((reg.1 _).mp hx).1 _ h).1)).mp h,
     fun h => (same _ ((((reg.1 _).mp hy).1 _ h).1)).mpr h⟩
  exact (read _ _).mpr ⟨pb,U,rp,eq.symm ▸ uy⟩

include base part stage col in
theoremₛ input_columns (gen : IdleGenerated_d pairs B E j D V z l Q) :
    IdleGenerated_d pairs B E v D V z l Q := by
  have st := stage
  obtain_dep ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,ff,_,_⟩ := st
  refine ⟨gen.1,?_,gen.2.2.1,?_⟩
  · intro p pb x px
    obtain_dep ⟨y,_,py⟩ := col.1.1.2.2 p ((part.1 _).mp pb).1
    have eq := ff.1.2 _ _ _ (principal_input_column Z base part stage col pb py) px
    exact eq ▸ gen.2.1 _ pb _ py
  intro N old cols tests
  exact gen.2.2.2 N old (fun p x pb pe px =>
    cols p x pb pe (principal_input_column Z base part stage col pb px)) tests

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation

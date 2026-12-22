import Formalizations.UniversalNull.CompleteCompose
import Formalizations.UniversalNull.ColumnMap
import YesMetaZFC.SetTheory.Boolean.OrderIsomorphism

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
variable {z₀ : M.Domain}
    (base : BooleanZF.Cba_d pairs K L z₀) (part : PositivePart_d M K L z₀ B R)
    (src : Regular_d M B R A T z) (pr : Projection_d pairs C S B R f)
    (reg : Regular_d M C S D V z) (alg : BooleanZF.Cba_d pairs A T z)
    (emb : Embedding_d pairs C f A T z D V F Y)
    (col : ColumnMap_d pairs K L z₀ D V z f j)

include base part src pr reg alg emb col in
theoremₛ column_hom : BooleanZF.Cbh_d pairs K L z₀ D V z j := by
  obtain_dep ⟨Ψ,iso,read,ord⟩ := identify_part Z base part src
  have first := base.order_iso_l pairs alg.toBoolean_d iso
    (fun _ _ _ _ px qy => (ord _ _ _ _ px qy).symm)
  have agree p X Y U (pX : ent p X j) (pU : ent p U Ψ) (uY : ent U Y F) : X = Y := by
    have hd := (reg.1 _).mp (col.1.1.output_mem_of_pairMember pX)
    have hy := (reg.1 _).mp (emb.1.function.output_mem_of_pairMember uY)
    have eq c (hc : M.mem c C) : M.mem c X ↔ M.mem c Y := by
      obtain_dep ⟨q,hq,cq⟩ := pr.1.2.2 c hc
      have pull := read_pull Z pr (((emb.2.1 _ _).mp uY).2) cq
      exact (col.2.2.2 _ _ pX c q cq).trans
        (((((read _ _).mp pU).2 q).trans (and_iff_right hq)).symm.trans pull.symm)
    exact Z.1.eq_of_same_members _ _ fun c =>
      ⟨fun cx => (eq c (hd.1 _ cx).1).mp cx,fun cy => (eq c (hy.1 _ cy).1).mpr cy⟩
  refine compose_complete Z first emb.1 ?_ col.1.1
  intro p X
  constructor
  · intro px
    obtain_dep ⟨U,hU,pu⟩ := iso.1.1.2.2 _ (col.1.1.input_mem_of_pairMember px)
    obtain_dep ⟨W,_,uw⟩ := emb.1.function.2.2 _ hU
    exact ⟨U,pu,(agree _ _ _ _ px pu uw).symm ▸ uw⟩
  rintro ⟨U,pu,ux⟩
  obtain_dep ⟨W,_,pw⟩ := col.1.1.2.2 _ (iso.1.1.input_mem_of_pairMember pu)
  exact agree _ _ _ _ pw pu ux ▸ pw

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation

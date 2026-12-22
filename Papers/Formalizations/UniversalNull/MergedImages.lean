import Formalizations.UniversalNull.StageNotPoint
import Formalizations.UniversalNull.MergeTemplate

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
variable {θ θ₀ θ₁ Δ Λ Γ Ψ Φ Ω Θ : M.Domain}
variable (oc : M.IsOrdinal c) (sk : M.IsCardinalSuccessor pairs k a)
variable {F₀ F₁ N₀ N₁ R₀ R₁ D₀ D₁ H₀ H₁ h₀ h₁ v₀ v₁ : M.Domain}
variable (col : M.IsSetInjectionFromTo pairs Λ D k)
variable (idx : ∀ i, M.mem i I ↔ Layout_d pairs c u Λ i)
open Forest RandomInput Insertion Samples
variable (book : LayoutBook_d pairs a c u Λ I J O H)
    (tables : TableReading pairs a c I J O H Δ B D₀ K V N S R)
    (named : NamedPoints_d M D₀ N)
    (sys : Fibres M B R B D₀ S)

include book tables in
theoremₛ point_names (si : ent i s K) (src : Placed_d pairs c u Λ i d Y θ r E v h W) :
    ∃ g, TagList_d pairs a h r g ∧ ∀ p m, M.mem p s → KPair_d M p i m →
      ∀ α, ent p α N ↔ ent m α g := by
  obtain_dep ⟨_,fh⟩ := book.2.2.1
  obtain_dep ⟨g,_,ig⟩ := fh.2.2 _ (tables.bij.1.1.input_mem_of_pairMember si)
  have read := (book.2.2.2 _ _ _ _ _ _ _ _ _ src).2.2 _ ig
  refine ⟨g,read,?_⟩
  intro p m hp pm α
  have pb := (indexed_point tables.hit si pm).mp hp
  refine (tables.names i g p m ig pb pm α).trans ⟨And.right,fun e => ⟨?_,e⟩⟩
  obtain_dep ⟨_,_,_,an⟩ := (read.2 _ _).mp e
  exact src.2.1 _ (src.2.2.2.2.2.1.1.1.input_mem_of_pairMember an)

variable (si : ent i s K) (tj : ent j t K)
    (src : Placed_d pairs c u Λ i d Y θ r₁ E v h W)
    (dst : Placed_d pairs c u Λ j d X θ r₀ E v h W)

include book tables si tj src dst in
theoremₛ common_serial (be : ent b e K)
    (ext : Placed_d pairs c u Λ b d₀ U η r E v g W) (join : M.IsUnionOfTwo U X Y)
    (together : MergedTags_d M E h r₀ r₁ r g)
    (hp : M.mem p s) (hx : M.mem x t) (pm : KPair_d M p i m) (xm : KPair_d M x j m) :
    ∃ y, M.mem y e ∧ Retains_d M N y p ∧ Retains_d M N y x := by
  obtain_dep ⟨n,na,nn,pn⟩ := indexed_serial tables.domain tables.hit si hp
  obtain rfl := (kpair_injective_l M pn pm).2
  have hm := (((book.2.2.2 _ _ _ _ _ _ _ _ _ src).2.1 _).mp nn).2
  have bm := ((book.2.2.2 _ _ _ _ _ _ _ _ _ ext).2.1 _).mpr ⟨na,hm⟩
  obtain_dep ⟨y,hy,ym⟩ := serial_exists Z tables.domain tables.bij tables.hit be na bm
  obtain_dep ⟨N₀,tag₀,old⟩ := point_names Z book tables tj dst
  obtain_dep ⟨N₁,tag₁,new⟩ := point_names Z book tables si src
  obtain_dep ⟨N₂,tag₂,all⟩ := point_names Z book tables be ext
  have tags := merged_labels Z dst.2.2.2.2 src.2.2.2.2 join ext.2.2.2.2 together hm tag₀ tag₁ tag₂
  exact ⟨y,hy,fun α pa => (all _ _ hy ym _).mpr ((tags _).mpr (.inr ((new _ _ hp pm _).mp pa))),
    fun α xa => (all _ _ hy ym _).mpr ((tags _).mpr (.inl ((old _ _ hx xm _).mp xa)))⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation

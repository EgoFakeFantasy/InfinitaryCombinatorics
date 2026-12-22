import Formalizations.UniversalNull.BirthOccurrences
import Formalizations.UniversalNull.RandomSampling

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
variable (ord : Cond_order_d M e J e) (hd : M.mem d e) (top : ∀ p, M.mem p e → ent p d J)
    (sm : Regular_d M e J X Y z)
    (base : BooleanZF.Cba_d pairs X Y z)
    (pr : Projection_d pairs C K e J f)
    (proj : ∀ x p, ent x p f ↔ M.mem x C ∧ ∃ a, KPair_d M x p a)
    (emb : Embedding_d pairs C f X Y z D V F U)

variable (M : Structure.{u}) in
set_predicate StageColumns_d / stageColumns_m (e J f D Φ) in M :=
  ⟪∀ r X, entry_sat_l(r,X,Φ) → r ∈ e ∧ X ∈ D ∧
    ∀ x p, entry_sat_l(x,p,f) →
      (entry_sat_l(p,r,J) → x ∈ X) ∧ (x ∈ X → cmp_sat_l(e,J,e,p,r))⟫

include ord hd top sm pr emb in
theoremₛ star_columns :
    ∃ Φ, fn Φ e D ∧ StageColumns_d M e J f D Φ ∧
      ∀ r X, ent r X Φ ↔ M.mem r e ∧ ∃ Y, Rpr_d e J e r Y ∧ ent Y X F := by
  obtain_dep ⟨g,fg,_,_,principal⟩ := completion_principal Z ord hd top sm
  obtainₛ Φ,ff,rule := ⟪F ∘ g⟫ via fg, emb.1.function
  refine ⟨Φ,ff,?_,?_⟩
  · intro r l rl
    obtain_dep ⟨hr,a,ra,al⟩ := (rule _ _).mp rl
    have ar := principal _ _ ra
    refine ⟨hr,ff.output_mem_of_pairMember rl,?_⟩
    intro x p xp
    have hp := pr.1.output_mem_of_pairMember xp
    have read := read_pull Z pr (((emb.2.1 _ _).mp al).2) xp
    refine ⟨fun h => read.mpr (ar.1.2.1 _ _ hr ⟨hp,proper Z hp,h⟩ ar.2.1),?_⟩
    intro xl
    exact ar.dense_l zf ord (read.mp xl) p (below_refl_l ord hp (proper Z hp))
  intro r l
  refine (rule _ _).trans ?_
  apply and_congr_right
  intro hr
  constructor
  · rintro ⟨a,ra,al⟩
    exact ⟨a,principal _ _ ra,al⟩
  rintro ⟨a,ra,al⟩
  obtain_dep ⟨b,_,rb⟩ := fg.2.2 _ hr
  have rb' := principal _ _ rb
  have eq := Z.1.eq_of_same_members a b (fun x => ⟨ra.2.2 b rb'.1 rb'.2.1 x,
    rb'.2.2 a ra.1 ra.2.1 x⟩)
  exact ⟨b,rb,eq ▸ al⟩

include proj in
theoremₛ column_compatible (col : StageColumns_d M e J f D Φ)
    (reg : Regular_d M C K D V z) (rx : ent r X Φ)
    (ax : M.mem a X) (ap : KPair_d M a p h) : Cmp_d M e J e p r := by
  have cx := col _ _ rx
  exact (cx.2.2 _ _ ((proj _ _).mpr ⟨(((reg.1 _).mp cx.2.1).1 _ ax).1,h,ap⟩)).2 ax

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation

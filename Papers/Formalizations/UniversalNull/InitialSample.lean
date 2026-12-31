import Formalizations.UniversalNull.RandomStage
import Formalizations.UniversalNull.PrincipalSample
import Formalizations.UniversalNull.BirthOccurrences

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
variable (stage : RandomStage_d pairs w P e J d X Y z A T t N C K c f D V F U L Λ Φ)
    (reads : StageReads M w P s R v O b B W e J) (os : Cond_order_d M s R s)
    (dom : ∀ p q, ent p q J → M.mem p e)
    (hs : M.mem a s) (great : ∀ q, M.mem q s → ent q a R)
    (sm : Regular_d M s R X₀ Y₀ z) (base : BooleanZF.Cba_d pairs X₀ Y₀ z)

include hw py stage reads os dom hs great sm base in
theoremₛ initial_sample (enum : Nat → M.Domain) (onto : Function.Surjective enum) :
    ∃ H Ψ Q i g Z₀, BirthTable_d pairs w P s R v O b B W e J d A L C H ∧
      SampleImage_d zf s R a C K c X₀ Y₀ D V z H Ψ Q i g Z₀ ∧
      Reg_map_d M s R s D V z Ψ ∧ (∀ p x, ent p x Ψ → M.mem x Z₀) ∧
      ∀ k, M.mem k w → ∀ μ, MarkRelation_d M v O b k P s B W e J μ →
        SampleSupport_d pairs w P μ s R e J k D V z Φ Ψ Λ := by
  obtain_dep ⟨ord,_,top,_,_,names,pool,step,dst,_,hc,high,_,_,proj,ro,alg,_,eval,_,_,col,_⟩ := stage
  obtain_dep ⟨H,table⟩ := birth_table Z w P s R v O b B W e J d A L C
  have occ := birth_occurrences Z hw py ord names step dst reads os table top pool eval.1 dom enum onto
  have belongs := fun p x (px : ent p x H) => ((table p x).mp px).1
  obtain_dep ⟨Ψ,Q,i,g,Z₀,img⟩ :=
    sample_image Z os hs great dst hc high ro alg occ enum onto belongs sm base
  have read := img.2.2.1
  refine ⟨H,Ψ,Q,i,g,Z₀,table,img,occurrence_regular Z dst ro occ img.2.1 read,
    fun _ _ px => principal_sample Z enum onto os hs great dst hc high ro alg sm belongs img px,?_⟩
  intro k hk μ mark
  obtain_dep ⟨Ψ',_,read',support⟩ := birth_events Z hw py ord names step dst ro eval hk mark table
    (fun _ _ rx _ mx _ _ ph => column_compatible proj col ro rx mx ph) enum onto
  intro m hm u hu r hr q hq I tube x y l rx qy il
  exact support _ hm _ hu _ hr _ hq _ tube _ _ _ rx ((read' _ _).mpr ((read _ _).mp qy)) il

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation

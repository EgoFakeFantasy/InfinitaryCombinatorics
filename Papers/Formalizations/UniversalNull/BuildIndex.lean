import Formalizations.UniversalNull.IndexedSystem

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
open Samples
variable {Δ W₂ : M.Domain}
variable (ord : fn O I W) (name : fn H I U)
    (someName : ∀ i x h, ent i h H → M.mem x a → ent i x J →
      ∃ r, M.mem r c ∧ ent x r h)
    (oneName : ∀ i x y h r, ent i h H → M.mem x a → M.mem y a →
      ent i x J → ent i y J → ent x r h → ent y r h → x = y)
variable (inh : ∀ i, M.mem i I → ∃ x, M.mem x a ∧ ent i x J)
    (self : ∀ i, M.mem i I → ent i i Δ)
    (trans : ∀ i j l, M.mem i I → M.mem j I → M.mem l I →
      ent i j Δ → ent j l Δ → ent i l Δ)
    (arrows : ∀ i j, M.mem i I → M.mem j I → ent j i Δ → StageArrow_d pairs a J O H i j)
    (weak : ∃ i, M.mem i I ∧ ∀ j, M.mem j I → ent j i Δ)

include ord name someName oneName inh self trans arrows weak in
theoremₛ build_index :
    ∃ B D K V N S R b, TableReading pairs a c I J O H Δ B D K V N S R ∧
      NamedPoints_d M D N ∧ Fibres M B R B D S ∧ M.mem b B ∧
      ∀ p, M.mem p B → ent p b R := by
  obtain_dep ⟨B,domain⟩ := stage_points Z I a J
  obtain_dep ⟨D,K,bij,hit⟩ := index_stages Z inh domain
  obtain_dep ⟨V,col,closed⟩ := index_order Z hit ord
  obtain_dep ⟨N,named,read⟩ := index_names Z domain bij hit name someName oneName
  obtain_dep ⟨S,steps,srefl,strans⟩ := index_steps Z bij Δ self trans
  obtain ⟨en,loc,apart⟩ := index_cover Z domain bij hit
  obtain_dep ⟨i,hi,low⟩ := weak
  obtain_dep ⟨d,hd,id'⟩ := bij.1.1.2.2 _ hi
  obtain_dep ⟨p,hp⟩ := stage_inhabited Z inh domain hi ((hit _ _).mp id').2
  have first e (he : M.mem e D) : ent e d S := by
    obtain_dep ⟨j,hj,je⟩ := bij.2 _ he
    exact (steps _ _ _ _ je id').mpr (low _ hj)
  have within e (he : M.mem e D) : ∀ p q, M.mem p e → ent p q V → M.mem q e := by
    obtain_dep ⟨j,_,je⟩ := bij.2 _ he
    exact fun _ _ => closed _ _ _ _ je
  obtain_dep ⟨R,b,sys,law,hb,unit⟩ :=
    boolean_fibres Z en apart srefl strans named loc within (by
      intro e d he hd ed
      obtain_dep ⟨j,hj,je⟩ := bij.2 _ he
      obtain_dep ⟨l,hl,ld⟩ := bij.2 _ hd
      exact present_arrow Z domain hit col read ld je (arrows l j hl hj
        ((steps _ _ _ _ je ld).mp ed))) hd hp first
  exact ⟨B,D,K,V,N,S,R,b,⟨domain,bij,hit,col,read,steps,law⟩,named,sys,hb,unit⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation

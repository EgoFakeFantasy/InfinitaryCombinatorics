import Formalizations.UniversalNull.CompressionFixed
import Formalizations.UniversalNull.RestrictLabels
import Formalizations.UniversalNull.KeySubaction

/-! Transfer all compression witnesses to the genuine restricted action graph. The tail events still use the original spatial labels. -/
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
open Forest Insertion Samples
open RandomInput BooleanZF
variable {Φ Ψ Δ Θ Φ₁ Ψ₁ Δ₁ Θ₁ H₁ N₁ B₁ : M.Domain}
    {b₂ H₂ T₂ t₂ W₂ C₂ S₂ c₂ f₂ D₂ V₂ F₂ k₂ Ψ₂ Φ₂ z₂ I₂ J₂ : M.Domain}
    (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (bs : BooleanStage_d pairs B R)
    (stage : RandomStage_d pairs w P B R b K H z A T t W C S c f D V F E k Ψ Φ)
    (part : PositivePart_d M D V z I J)
    (stage₂ : RandomStage_d pairs w P I J b₂ K₂ H₂ z A₂ T₂ t₂ W₂ C₂ S₂ c₂ f₂ D₂ V₂ F₂ E₂ k₂ Ψ₂ Φ₂)
    (split : BitSplit_d pairs w h l)
variable {B₀ R₀ K₃ H₀ C₀ S₀ f₀ G₀ F₀ k₀ D₀ V₀ Φ₀ Ψ₀ I₀ J₀ Δ₄ : M.Domain}
    (bs₀ : BooleanStage_d pairs B₀ R₀)
    (old : RandomStage_d pairs w P B₀ R₀ b₀ K₃ H₀ z A₀ T₀ t₀ W₀ C₀ S₀ c₀ f₀ D₀ V₀ F₀ G₀ k₀ Ψ₀ Φ₀)
    (pos : PositivePart_d M D₀ V₀ z I₀ J₀)
    (path : InputPath_d pairs D₀ V₀ z Φ₀ Ψ₀ D V z Φ Ψ Δ g)
    (leg : ProjectSection_d pairs I J I₀ J₀ q Δ₄)
    (res : ∀ i j, ent i j Δ₄ → ent i j g)
variable (grid : Prefix.Bits_d M w L O o e)
variable {α₁ : M.Domain}
open Prefix
variable {Γ Γ₁ π i₁ j₁ k₁ u₂ v₂ : M.Domain}
variable {Γ₀ : M.Domain}
variable (ps : ProjectSection_d pairs B R B₀ R₀ π Δ)
    (exactLeg : ∀ i j, ent i j Δ₄ ↔ M.mem i I₀ ∧ ent i j g)
open Support
variable {F₃ G₃ G₄ Γ₃ Γ₄ : M.Domain}
    (rep : LabelAction_d pairs F₃ Y L G₃ Γ₃) (alg : BooleanZF.Cba_d pairs Y L o)
    (stable : ∀ a, M.mem a G₃ → ∀ x y, ent x y a → (M.mem x Q ↔ M.mem y Q))
    (sm : PositivePart_d M Q L o B₀ R₀)
    (small : LabelAction_d pairs F₃ Q L G₄ Γ₄)
    (restriction : LabelRestriction_d M Q Γ₃ Γ₄)

include rep sm small restriction in
theoremₛ relabel_compression (comp : Compresses_d pairs w P B₀ D V Φ Ψ I Γ₃) :
    Compresses_d pairs w P B₀ D V Φ Ψ I Γ₄ := by
  intro p hp i hi U cu ne d hd
  obtain_dep ⟨m,hm,L',O,o',e,Δ',finL,lay,bits,kept,supp,u,hu,hits⟩ := comp p hp i hi U cu ne d hd
  obtainₛ Λ,cut := ⟪t ∈ Γ₄ | ∃ σ γ τ, kpair_sat_l(t,σ,τ) ∧ entry_sat_l(σ,γ,Δ')⟫
  refine ⟨m,hm,L',O,o',e,Λ,finL,lay,bits,kept,?_,u,hu,?_⟩
  · rintro σ τ ⟨t,st,ht⟩
    obtain_dep ⟨t4,f,g,h,fh,fg⟩ := (cut _).mp ht
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M st fh
    exact ⟨⟨t,st,t4⟩,(supp _ _ fg).2⟩
  intro n hn a ha au
  obtain_dep ⟨r,hr,ra,l,hl,nl,A,σ,γ,q,y,C,v,fq,send,sg,pq,qy,ry,ev,cv,rv⟩ :=
    hits n hn a ha au
  have data := (supp _ _ sg).1
  obtain_dep ⟨τ,_,st⟩ := small.1.2.2 _ (rep.1.input_mem_of_pairMember data)
  have pq' := (restriction _ _ _ data st _ _).mpr ⟨((sm.1 _).mp hp).1,pq⟩
  obtain_dep ⟨t,ts,ht⟩ := st
  exact ⟨r,hr,ra,l,hl,nl,A,σ,τ,q,y,C,v,fq,send,⟨t,ts,(cut _).mpr
    ⟨ht,σ,γ,τ,ts,sg⟩⟩,pq',qy,ry,ev,cv,rv⟩

include hw py onto stage part old pos ps rep alg stable sm small restriction in
theoremₛ restrict_compression_fixed (id : ∀ p x, ent p x Δ ↔ M.mem p B₀ ∧ x = p)
    (comp : Compresses_d pairs w P B D V Φ Ψ I Γ₃) :
    Compresses_d pairs w P B₀ D₀ V₀ Φ₀ Ψ₀ I₀ Γ₄ := by
  apply relabel_compression Z rep sm small restriction
  intro q hq i hi
  have pres : PreservesKey_d M w P Γ₃ i Δ := by
    intro σ γ sg _ p x y px xy
    obtain ⟨hp,rfl⟩ := (id _ _).mp px
    obtain ⟨hQ,nz⟩ := (sm.1 _).mp hp
    have hy := (stable _ (rep.1.output_mem_of_pairMember sg) _ _ xy).mp hQ
    have yn := mt ((label_zero Z rep alg sg).zero _ _ xy).mpr nz
    exact ⟨y,xy,(id _ _).mpr ⟨(sm.1 _).mpr ⟨hy,yn⟩,rfl⟩⟩
  exact descend_key Z hw py enum onto stage part old pos ps pres
    (fun r hr => comp _ hr i hi) q hq

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation

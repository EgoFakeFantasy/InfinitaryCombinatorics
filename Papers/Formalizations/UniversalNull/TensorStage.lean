import Formalizations.UniversalNull.TensorBook
import Formalizations.UniversalNull.KeyMovement
import Formalizations.UniversalNull.DiagonalStage

/-! Realize the full diagonal action for all tapes in the given random stage, including its values on clopens and old columns. -/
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
open Prefix
variable (part₂ : PositivePart_d M D₂ V₂ z I₂ J₂)
open Support Compression
variable {Γ₀ Γ₁ Γ₂ : M.Domain}
variable {π : M.Domain}
variable {Ω Ω₀ Ω₁ Ω₂ Ω₃ Γ G₀ G₁ G₂ : M.Domain}
    (mono : M.IsSetInjectionFromTo pairs g w w)
variable {F₀ U' G₃ G₄ Γ₃ Γ₄ Ξ Ξ' : M.Domain}
    (cart : prod X w P) (fam : Family_d pairs w P X F₀) (grp : AutGroup_d M X U' F₀)
    (alg : Cba_d pairs Y L z) (pp : PositivePart_d M Y L z B R)
    (rep : LabelAction_d pairs F₀ Y L G₃ Γ)
    (small : fin Ω) (idx : TapeIndex_d M w Ω Ω₀)

variable (Λ : kpair_convention_l.Interpretation M) in
set_predicate TensorMoves_d / tensorMoves_m (w P Ω Ω₀ B Φ Ψ Γ Γ₁) in M using Λ :=
  ⟪∀ σ γ β, entry_sat_l(σ,γ,Γ) → entry_sat_l(σ,β,Γ₁) →
    ∃ τ α, Prefix.unaryAction_sat_l(w,P,σ,τ) ∧ Prefix.tensor_sat_l(w,P,Ω,Ω₀,τ,α) ∧
      inputMotion_sat_l(w,P,B,Φ,Ψ,γ,β,α)⟫

variable (M : Structure.{u}) in
set_predicate LabelInvariant_d / labelInvariant_m (Γ p) in M :=
  ⟪∀ σ β, entry_sat_l(σ,β,Γ) → entry_sat_l(p,p,β)⟫

include hw py onto stage part cart fam grp alg pp rep small idx in
theoremₛ tensor_stage :
    ∃ G₁ Γ₁, LabelAction_d pairs F₀ D V G₁ Γ₁ ∧
      TensorMoves_d pairs w P Ω Ω₀ B Φ Ψ Γ Γ₁ := by
  obtain_dep ⟨π,one⟩ := unary_book Z hw py cart fam
  obtain_dep ⟨ψ,many⟩ := tensor_book Z hw py small idx cart fam one
  obtain_dep ⟨K₂,H₂,A₂,T₂,t₂,W₂,C₂,S₂,c₂,f₂,D₂,V₂,F₂,E₂,k₂,Ψ₂,Φ₂,stage₂⟩ :=
    random_after_stage Z hw py enum onto stage part
  obtain_dep ⟨I₂,J₂,part₂⟩ := positive_part Z D₂ V₂ z
  obtain_dep ⟨G₁,Γ₁,_,j,up,_,_,_,col,equ,lifts,_⟩ :=
    diagonal_stage Z enum onto w P B R b K H z A T t W C S c f D V F E k Ψ Φ I J
      C K₂ H₂ A₂ T₂ t₂ W₂ C₂ S₂ c₂ f₂ D₂ V₂ F₂ E₂ k₂ Ψ₂ Φ₂ I₂ J₂
      hw py stage part stage₂ part₂ X U' F₀ Y L z G₃ Γ ψ cart grp alg pp rep many.1
  refine ⟨G₁,Γ₁,up,?_⟩
  intro σ γ β sg sb
  obtain_dep ⟨live,β',N,α,l,d,sb',⟨ρ,aut,fix,_,diag⟩,adm,cf,named,sh⟩ := lifts _ _ sg
  have eq := up.1.1.2 _ _ _ sb' sb
  subst β'
  obtain_dep ⟨τ,st,ten⟩ := many.2 _ _ sh
  have tmp := stage
  obtain_dep ⟨ord,_,top,_,_,names,pool,step,_,_,_,_,_,_,_,reg,_,_,ev,_,ff,_⟩ := tmp
  refine ⟨τ,α,one.2 _ _ st,ten,live,?_,⟨l,adm.1⟩,?_⟩
  · have compat p x (px : ent p x Φ) : ent p x j := by
      have hp := ff.input_mem_of_pairMember px
      obtain_dep ⟨a,_,pa⟩ := col.1.1.2.2 p ((pp.1 _).mp hp).1
      exact ff.1.2 _ _ _ (principal_input_column Z alg pp stage col hp pa) px ▸ pa
    exact fun _ _ _ _ pq px qy => equ _ _ _ sg sb _ _ _ _ pq (compat _ _ px) (compat _ _ qy)
  intro U W x y pre ux wy
  obtain_dep ⟨_,r,cr,e₁⟩ := (ev.2 _ _).mp ux
  obtain_dep ⟨cl,s,cs,e₂⟩ := (ev.2 _ _).mp wy
  exact diagonal_event Z enum onto ord top names hw py adm.1 cf named ev.1 cs cr cl pre
    pool step aut fix reg diag e₂ e₁

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation

import Formalizations.UniversalNull.CompressionLoss
import Formalizations.UniversalNull.UnaryAdmissible
import Formalizations.UniversalNull.SourceTransfer

/-! Read the payload following the chosen unary key. A sufficiently long
raw cylinder meets this key in at most one short data cylinder. The all-ones
sequence is handled separately. -/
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
open Prefix
variable {Φ Ψ : M.Domain}
    (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (bs : BooleanStage_d pairs B R)
    (stage : RandomStage_d pairs w P B R b K H z A T t W C S c f D V F E k Ψ Φ)
open Support
variable (part : PositivePart_d M D V z I J) {Γ Γ₁ Γ₂ H₁ δ : M.Domain}

include Z hw in
theoremₛ lane_length (hi : M.mem i w) (hn : M.mem n w) :
    ∃ d, M.mem d w ∧ ∀ m a, M.MemberSubset d m → ∃ v,
      ∀ x y, Unary_d pairs w i x y → Agree_d M m a y → Agree_d M n v x := by
  obtain_dep ⟨j,sj,hj⟩ := hw.1.2 _ hi
  obtain_dep ⟨d,add,_⟩ := ZF.ordinalAddition_existsUnique zf pairs j ((hw.isOrdinal kp).mem hn)
  refine ⟨d,ZF.ordinalAddition_mem_omega zf pairs hw hj hn add,?_⟩
  intro m a dm
  by_cases ne : ∃ x y, Unary_d pairs w i x y ∧ Agree_d M m a y
  · obtain_dep ⟨v,u,⟨k,_,sk,vu⟩,au⟩ := ne
    have eq := Z.1.eq_of_same_members k j fun x => (sk x).trans (sj x).symm
    subst k
    refine ⟨v,?_⟩
    rintro x y ⟨l,_,sl,xy⟩ ay
    have eq := Z.1.eq_of_same_members l j fun x => (sl x).trans (sj x).symm
    subst l
    exact (agreement Z hw hj hn add vu xy).mpr (trim dm (link (flip au) ay))
  exact ⟨a,fun x y h e => (ne ⟨x,y,h,e⟩).elim⟩

include Z hw py in
theoremₛ shield_unary (pieces : Pieces_d pairs w P X n σ)
    (act : UnaryAction_d pairs w P σ h) (supp : SupportedAt_d M w P i A σ)
    (cut : ∀ x, M.mem x A → ¬ Agree_d M j v x)
    (cyl : Tube_d M P m a U)
    (lane : ∀ x y, Unary_d pairs w i x y → Agree_d M m a y → Agree_d M j v x) :
    ∀ y, M.mem y U → ent y y h := by
  intro y hy
  obtain ⟨yp,ay⟩ := (cyl y).mp hy
  apply write_unary Z hw py pieces act yp yp
  by_cases eq : y = w
  · exact .inl ⟨eq,eq⟩
  obtain_dep ⟨k,hk,x,hx,xy⟩ := decode_input Z hw py yp eq
  refine .inr ⟨k,hk,k,hk,x,hx,x,hx,xy,xy,supp k hk x hx ?_⟩
  rintro ⟨rfl,xa⟩
  exact cut _ xa (lane _ _ xy ay)

theoremₛ shield_key (hk : M.mem k w) (act : OnKey_d P k σ h)
    (supp : SupportedAt_d M w P i A σ) (cut : ∀ x, M.mem x A → ¬ Agree_d M j a x)
    (jm : M.MemberSubset j m) (cyl : Tube_d M P m a U) :
    ∀ y, M.mem y U → ent y y h := by
  intro y hy
  obtain ⟨yp,ay⟩ := (cyl y).mp hy
  exact act y yp y yp (supp k hk y yp fun bad => cut _ bad.2 (trim jm ay))

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation

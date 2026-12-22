import Formalizations.UniversalNull.TwinSupport
import Formalizations.UniversalNull.MatrixDifference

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
variable (prep : Prepared pairs w a B R D S) (hv : M.mem v D)
    (rel : ∀ x y, ent x y L ↔ M.mem x v ∧ M.mem y v ∧ ent x y R)
    {Γ : M.Domain → Prop} (g₀ : Generic_d M v L v Γ)
    (hs : M.mem s D) (ht : M.mem t D) (hu : M.mem u D)
    (us : ent u s S) (ut : ent u t S)
local_alias "Base" => extension_l M zf v L v Γ
local_alias "zBase" => preserves_zfc_l (prep.sys.restricted_order Z hv rel) Z g₀
variable (tw : TwinProjection_d pairs s t u v R F G)
    {Ω : M.Domain → Prop} (gen : Generic_d M B R B Ω)
    (hit : ∃ x, M.mem x u ∧ Ω x) (fix : ∀ z, M.mem z v → (Γ z ↔ Ω z))

include prep hv rel g₀ hs ht hu us ut tw in
theoremₛ twin_split (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (low : ∀ i, M.mem i c → ∀ n, M.mem n w → Lower_d M B R B (fun p => RowBit_d M H i n p))
    (diff : MatrixApart_d M w c B R H) (hi : M.mem i c) (hj : M.mem j c) (ne : i ≠ j)
    (ri : ReadsIndex_d M w B R H s i) (rj : ReadsIndex_d M w B R H t j)
    (copy : ∀ a b, ent a b F → ∀ n, M.mem n w → (RowBit_d M H i n a ↔ RowBit_d M H j n b))
    (hp : M.mem p s) (hq : M.mem q s) (ap : Accepted M G Γ p) (aq : Accepted M G Γ q) :
    ∃ l r, M.mem l s ∧ M.mem r s ∧ Accepted M G Γ l ∧ Accepted M G Γ r ∧
      ent l p R ∧ ent r q R ∧
      ∃ n, M.mem n w ∧ ∀ a b, M.mem a s → M.mem b s → ent a l R → ent b r R →
        (RowBit_d M H i n a ↔ ¬RowBit_d M H i n b) := by
  obtain_dep ⟨q',_,qq'⟩ := tw.1.1.1.2.2 q hq
  obtain_dep ⟨Ω,gen,hit,gp,gq,fix⟩ := twin_extension Z prep hv rel g₀ hs ht hu enum onto tw hp hq ap aq qq'
  obtain_dep ⟨n,hn,apart⟩ := matrix_difference Z prep gen low diff hi hj ne

  obtain_dep ⟨l,hl,gl,lp,left⟩ := settle_below Z prep hs gen ri hn (low _ hi _ hn) hp gp
  obtain_dep ⟨r',hr',gr,rq',right⟩ := settle_below Z prep ht gen rj hn (low _ hj _ hn)
    (tw.1.1.1.output_mem_of_pairMember qq') gq
  obtain_dep ⟨l',_,ll'⟩ := tw.1.1.1.2.2 l hl
  obtain_dep ⟨r,hr,rr'⟩ := tw.1.2 r' hr'
  have al := accept_both Z prep hv hs ht hu us ut tw gen hit fix hl ll' (.inl gl)
  have ar := accept_both Z prep hv hs ht hu us ut tw gen hit fix hr rr' (.inr gr)
  have order := tw.2.2.1
  refine ⟨l,r,hl,hr,al,ar,lp,(order r hr q hq r' q' rr' qq').mpr rq',n,hn,?_⟩
  intro a b ha hb la br
  obtain_dep ⟨b',hb',bb'⟩ := tw.1.1.1.2.2 b hb
  have rt := (order b hb r hr b' r' bb' rr').mp br
  exact (left _ ha la).trans (apart.trans (not_congr
    ((copy _ _ bb' _ hn).trans (right _ hb' rt)).symm))

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation

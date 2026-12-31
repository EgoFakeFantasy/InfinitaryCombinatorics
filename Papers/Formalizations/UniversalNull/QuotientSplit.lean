import Formalizations.UniversalNull.QuotientBits
import Formalizations.UniversalNull.TwinSplit
import Formalizations.UniversalNull.SlotSeparation
import Formalizations.UniversalNull.QuotientDomain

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
    {N : Structure.{u}} (zn : N.Models ZFC) (ι : M.Domain → N.Domain)
    (inj : Function.Injective ι) (all : ∀ x y, N.mem y (ι x) ↔ ∃ r, M.mem r x ∧ ι r = y)
    {A' : N.Domain} (gs : ∀ y, N.mem y A' ↔ ∃ p, Γ p ∧ ι p = y)
    (low : ∀ i, M.mem i c → ∀ n, M.mem n w → Lower_d M B R B (fun p => RowBit_d M H i n p))
    (diff : MatrixApart_d M w c B R H) (hi : M.mem i c) (hj : M.mem j c) (ne : i ≠ j)
    (ri : ReadsIndex_d M w B R H s i) (rj : ReadsIndex_d M w B R H t j)
    (copy : ∀ a b, ent a b F → ∀ n, M.mem n w → (RowBit_d M H i n a ↔ RowBit_d M H j n b))
local_alias "im" => image_member_l ι inj all
include prep hv rel g₀ hs ht hu us ut tw inj all low diff hi hj ne ri rj copy

include zn gs in
theoremₛ quotient_split (enum : Nat → M.Domain) (onto : Function.Surjective enum) :
    ∃ Q V' H' K', (∀ y, N.mem y Q ↔ ∃ p, M.mem p s ∧ Accepted M G Γ p ∧ ι p = y) ∧
      Cond_order_d N Q V' Q ∧
      (∀ p q, N.mem (ι p) Q → N.mem (ι q) Q → (Entry_d N (ι p) (ι q) V' ↔ ent p q R)) ∧
      RowQuotient.Bits N (ι w) Q V' H' K' ∧
      (∀ n p, M.mem n w → N.mem (ι p) Q → (Entry_d N (ι n) (ι p) H' ↔ RowBit_d M H i n p)) ∧
      Forest.Split_d N (ι w) Q V' H' := by
  obtain_dep ⟨Q,read⟩ := quotient_domain Z zn ι inj all gs s G
  obtain_dep ⟨V',ord,le⟩ := quotient_order Z zn ι inj all read (prep.sys.localOrder hs)
  obtain_dep ⟨H',K',bits,val⟩ := quotient_bits Z zn ι inj all read ord le
    (prep.sys.inside _ hs) (low _ hi)
  refine ⟨Q,V',H',K',read,ord,le,bits,val,?_⟩
  intro x hx y hy
  obtain_dep ⟨p,hp,ap,rfl⟩ := (read _).mp hx
  obtain_dep ⟨q,hq,aq,rfl⟩ := (read _).mp hy
  obtain_dep ⟨l,r,hl,hr,al,ar,lp,rq,n,hn,opp⟩ :=
    twin_split Z prep hv rel g₀ hs ht hu us ut tw enum onto low diff hi hj ne ri rj copy hp hq ap aq
  have ll := (read _).mpr ⟨l,hl,al,rfl⟩
  have rr := (read _).mpr ⟨r,hr,ar,rfl⟩
  refine ⟨ι l,ll,ι r,rr,(le _ _ ll hx).mpr lp,(le _ _ rr hy).mpr rq,ι n,(im).mpr hn,?_⟩
  intro x hx y hy xl yr
  obtain_dep ⟨a,ha,_,rfl⟩ := (read x).mp hx
  obtain_dep ⟨b,hb,_,rfl⟩ := (read y).mp hy
  exact (val _ _ hn hx).trans ((opp a b ha hb ((le _ _ hx ll).mp xl)
    ((le _ _ hy rr).mp yr)).trans (not_congr (val _ _ hn hy).symm))

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation

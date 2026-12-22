import Formalizations.UniversalNull.VotesOnOld
import Formalizations.UniversalNull.VoteWindow
import Formalizations.UniversalNull.TwinProjection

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
open Forest RandomInput
variable {N₀ N₁ : Structure.{u}} (z₀ : N₀.Models ZFC) (ι : M.Domain → N₀.Domain)
    (inj : Function.Injective ι) (all : ∀ x y, N₀.mem y (ι x) ↔ ∃ p, M.mem p x ∧ ι p = y)
    {Γ Δ : M.Domain → Prop} {P' X' Q' V' H' K' D' J' : N₀.Domain}
    (live : ∀ y, N₀.mem y Q' ↔ ∃ p, M.mem p s ∧ Accepted M G Γ p ∧ ι p = y)
    (ord : Cond_order_d N₀ Q' V' Q') (hb : N₀.mem (ι b) Q')
    (le : ∀ p q, N₀.mem (ι p) Q' → N₀.mem (ι q) Q' → (Entry_d N₀ (ι p) (ι q) V' ↔ ent p q R))
    (pw : N₀.IsPowerSetOf P' (ι w))
    (sys : System_d (pairing z₀) (ι w) P' X' Q' V' (ι b) D' J')
    (hk : M.mem k w) {Ω : N₀.Domain → Prop} (gen : Generic_d N₀ D' J' D' Ω)
    (seen : ∀ x, M.mem x P → ∀ p, M.mem p s →
      (Seen M μ x p Δ ↔ ∃ a, Ω a ∧ Label_d N₀ a (ι k) (ι x) (ι p)))
local_alias "im" => image_member_l ι inj all

include py inj all pw in
theoremₛ old_input (hx : M.mem x P) : N₀.mem (ι x) P' := by
  apply (pw _).mpr
  intro i ix
  obtain_dep ⟨j,hj,rfl⟩ := (all _ _).mp ix
  exact (im).mpr ((py _).mp hx _ hj)

include py inj all live pw sys hk gen seen le in
theoremₛ quotient_coherent (hx : M.mem x P) (hp : M.mem p s) (hq : M.mem q s)
    (vp : Seen M μ x p Δ) (vq : Seen M μ x q Δ) :
    ∃ r, M.mem r s ∧ ent r p R ∧ ent r q R := by
  obtain_dep ⟨a,ga,ap⟩ := (seen x hx p hp).mp vp
  obtain_dep ⟨c,gc,cq⟩ := (seen x hx q hq).mp vq
  have hp' := label_mem z₀ ((sys.2.1 _).mp (gen.proper _ ga).1).1 ap
  have hq' := label_mem z₀ ((sys.2.1 _).mp (gen.proper _ gc).1).1 cq
  obtain_dep ⟨d,hd,dp,dq⟩ := vote_common z₀ gen sys ((im).mpr hk)
    (old_input py ι inj all pw hx) ga gc ap cq
  obtain_dep ⟨r,hr,_,rfl⟩ := (live _).mp hd
  exact ⟨r,hr,(le _ _ hd hp').mp dp,(le _ _ hd hq').mp dq⟩

variable (bits : RowQuotient.Bits N₀ (ι w) Q' V' H' K')
    (law : ∀ n p, M.mem n w → N₀.mem (ι p) Q' → (Entry_d N₀ (ι n) (ι p) H' ↔ RowBit_d M H δ n p))
    (split : Split_d N₀ (ι w) Q' V' H') (z₁ : N₁.Models ZFC)
    (j₁ : M.Domain → N₁.Domain) (σ₁ : N₀.Domain → N₁.Domain)
    (si : Function.Injective σ₁) (sf : ∀ x y, N₁.mem y (σ₁ x) ↔ ∃ a, N₀.mem a x ∧ σ₁ a = y)
    (agree : ∀ x, σ₁ (ι x) = j₁ x)
    {A' : N₁.Domain} (gs : ∀ y, N₁.mem y A' ↔ ∃ p, Ω p ∧ σ₁ p = y)

include Z hw py inj all live pw sys hk gen seen ord hb bits law split z₁ si sf agree gs in
theoremₛ quotient_votes :
    ∃ f, GoodVotes M N₁ (pairing z₁) j₁ w P μ H δ s Δ f := by
  obtain_dep ⟨Y,py'⟩ := ZF.exists_powerSet (ZFC.models_zf_l z₁) (σ₁ (ι w))
  have nat := image_omega_kp_l ι inj all zf (ZF.modelsKP (ZFC.models_zf_l z₀)) hw
  obtain_dep ⟨f,ff,uni,sep,rd⟩ := votes_on_old z₀ z₁ σ₁ si sf gen gs nat pw sys bits
    ((im).mpr hk) py' ord hb split
  have same : (∃ Q, N₁.IsPowerSetOf Q (j₁ w) ∧ N₁.IsSetFunctionFromTo (pairing z₁) f Q Q) ∧
      Uniform_d N₁ (j₁ w) f ∧ Separates_d N₁ (j₁ w) f := by
    rw [←agree w]
    exact ⟨⟨Y,py',ff⟩,uni,sep⟩
  refine ⟨f,same.1,same.2.1,same.2.2,?_⟩
  intro x hx y xy n hn
  rw [←agree x] at xy
  rw [←agree n]
  apply (rd _ (old_input py ι inj all pw hx) y xy _ ((im).mpr hn)).trans
  constructor
  · rintro ⟨a,ga,d,ad,nd⟩
    have hd := label_mem z₀ ((sys.2.1 _).mp (gen.proper _ ga).1).1 ad
    obtain_dep ⟨p,hp,_,rfl⟩ := (live _).mp hd
    exact ⟨p,hp,(law _ _ hn hd).mp nd,(seen _ hx _ hp).mpr ⟨a,ga,ad⟩⟩
  rintro ⟨p,hp,np,vp⟩
  obtain_dep ⟨a,ga,ap⟩ := (seen _ hx _ hp).mp vp
  exact ⟨a,ga,ι p,ap,(law _ _ hn
    (label_mem z₀ ((sys.2.1 _).mp (gen.proper _ ga).1).1 ap)).mpr np⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation

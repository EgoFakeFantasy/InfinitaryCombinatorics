import Formalizations.UniversalNull.TwinSupport
import Formalizations.UniversalNull.Front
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

open Forest Insertion

def AcceptsDense (M : Structure.{u}) (s R G : M.Domain) (Γ : M.Domain → Prop) : Prop :=
  ∀ E, DenseLabels_d M s R E → ∀ p, M.mem p s → Accepted M G Γ p →
    ∃ q, M.mem q s ∧ M.mem q E ∧ ent q p R ∧ Accepted M G Γ q

include prep hv rel g₀ hs ht hu us ut tw in
theoremₛ accepted_dense (enum : Nat → M.Domain) (onto : Function.Surjective enum) :
    AcceptsDense M s R G Γ := by
  intro E dense p hp ap
  obtain_dep ⟨p',_,pp'⟩ := tw.1.1.1.2.2 _ hp
  obtain_dep ⟨Ω,g,hit,gp,_,fix⟩ :=
    twin_extension Z prep hv rel g₀ hs ht hu enum onto tw hp hp ap ap pp'
  have localG := prep.sys.local_generic Z hs g ⟨p,hp,gp⟩
  obtainₛ X,cut := ⟪x ∈ s | x ∈ E ∧ entry_sat_l(x,p,R)⟫
  obtain_dep ⟨q,gq,qx⟩ := localG.meets p ⟨hp,gp⟩ X (by
    intro y yp
    obtain_dep ⟨r,hr,re,ry⟩ := dense _ yp.1
    exact ⟨r,⟨hr,(prep.sys.inside _ hs _ hr).2,ry⟩,(cut _).mpr
      ⟨hr,re,(prep.sys.localOrder hs).trans _ _ _ hr yp.1 hp ry yp.2.2⟩⟩)
  obtain ⟨hq,qe,qp⟩ := (cut _).mp qx
  obtain_dep ⟨q',_,qq'⟩ := tw.1.1.1.2.2 _ hq
  exact ⟨q,hq,qe,qp,accept_both Z prep hv hs ht hu us ut tw g hit fix hq qq' (.inl gq.2)⟩

include inj all in
theoremₛ transfer_dense (live : AcceptsDense M s R G Γ) (dense : DenseLabels_d M s R E)
    {Q' V' : N.Domain}
    (read : ∀ y, N.mem y Q' ↔ ∃ p, M.mem p s ∧ Accepted M G Γ p ∧ ι p = y)
    (order : ∀ p q, N.mem (ι p) Q' → N.mem (ι q) Q' →
      (Entry_d N (ι p) (ι q) V' ↔ ent p q R)) :
    DenseLabels_d N Q' V' (ι E) := by
  intro x hx
  obtain_dep ⟨p,hp,ap,rfl⟩ := (read _).mp hx
  obtain_dep ⟨q,hq,qe,qp,aq⟩ := live _ dense _ hp ap
  have hq' := (read _).mpr ⟨q,hq,aq,rfl⟩
  exact ⟨ι q,hq',(image_member_l ι inj all).mpr qe,(order _ _ hq' hx).mpr qp⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation

import Formalizations.UniversalNull.TwinProjection
import Formalizations.UniversalNull.MatrixValue
import Formalizations.UniversalNull.DecisionComplement
import Formalizations.UniversalNull.PetalDecision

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
variable {Γ : M.Domain → Prop} {N : Structure.{u}} (zn : N.Models ZFC)
    (ι : M.Domain → N.Domain) (inj : Function.Injective ι)
    (all : ∀ x y, N.mem y (ι x) ↔ ∃ r, M.mem r x ∧ ι r = y)
    {A' Q' U' : N.Domain} (gs : ∀ y, N.mem y A' ↔ ∃ p, Γ p ∧ ι p = y)
local_alias "im" => image_member_l ι inj all
local_alias "edge" => image_entry_iff_l ι inj all (KP.exists_pair kp) zn.1

include Z zn inj all gs in
theoremₛ quotient_domain (s G : M.Domain) :
    ∃ Q, ∀ y, N.mem y Q ↔ ∃ p, M.mem p s ∧ Accepted M G Γ p ∧ ι p = y := by
  let S' := ι s
  let G' := ι G
  obtainₛ Q,read := ⟪x ∈ S' | ∃ z ∈ A', entry_sat_l(x,z,G')⟫
  refine ⟨Q,?_⟩
  intro y
  constructor
  · intro hy
    obtain_dep ⟨ys,z,hz,yz⟩ := (read y).mp hy
    obtain_dep ⟨p,hp,rfl⟩ := (all s _).mp ys
    obtain_dep ⟨q,gq,rfl⟩ := (gs _).mp hz
    exact ⟨p,hp,⟨q,(edge _ _ _).mpr yz,gq⟩,rfl⟩
  rintro ⟨p,hp,⟨q,pq,gq⟩,rfl⟩
  exact (read _).mpr ⟨(im).mpr hp,ι q,(gs _).mpr ⟨q,gq,rfl⟩,(edge _ _ _).mp pq⟩

variable (read : ∀ y, N.mem y Q' ↔ ∃ p, M.mem p s ∧ Accepted M G Γ p ∧ ι p = y)

include inj read in
theoremₛ in_quotient : N.mem (ι p) Q' ↔ M.mem p s ∧ Accepted M G Γ p := by
  refine (read _).trans ⟨?_,fun h => ⟨p,h.1,h.2,rfl⟩⟩
  rintro ⟨q,hq,aq,eq⟩
  exact inj eq ▸ And.intro hq aq

include Z zn inj all read in
theoremₛ quotient_order (ord : Cond_order_d M s R B) :
    ∃ V, Cond_order_d N Q' V Q' ∧
      ∀ p q, N.mem (ι p) Q' → N.mem (ι q) Q' → (Entry_d N (ι p) (ι q) V ↔ ent p q R) := by
  obtain_dep ⟨V,rel⟩ := choose_restriction zn Q' (ι R)
  have transfer p q (hp : N.mem (ι p) Q') (hq : N.mem (ι q) Q') :=
    (rel (ι p) (ι q)).trans (show _ ↔ ent p q R from
      ⟨fun h => (edge _ _ _).mpr h.2.2,fun h => ⟨hp,hq,(edge _ _ _).mp h⟩⟩)
  refine ⟨V,⟨?_,?_,?_⟩,transfer⟩
  · intro x hx
    obtain_dep ⟨p,hp,_,rfl⟩ := (read x).mp hx
    exact (transfer _ _ hx hx).mpr (ord.refl _ hp)
  · intro x y z hx hy hz xy yz
    obtain_dep ⟨p,hp,_,rfl⟩ := (read x).mp hx
    obtain_dep ⟨q,hq,_,rfl⟩ := (read y).mp hy
    obtain_dep ⟨r,hr,_,rfl⟩ := (read z).mp hz
    exact (transfer _ _ hx hz).mpr (ord.trans _ _ _ hp hq hr ((transfer _ _ hx hy).mp xy)
      ((transfer _ _ hy hz).mp yz))
  exact fun x _ xx => (KP.mem_irrefl_d (ZF.modelsKP (ZFC.models_zf_l zn)) Q'
    ((rel _ _).mp xx).2.1).elim

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation

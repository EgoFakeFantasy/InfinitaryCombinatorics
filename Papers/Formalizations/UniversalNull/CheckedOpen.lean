import Formalizations.UniversalNull.Coordinates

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
open Forest Insertion
variable {N₁ : Structure.{u}} (Z' : N₁.Models ZFC) (e : M.Domain → N₁.Domain)
    (inj : Function.Injective e) (full : ∀ q v, N₁.mem v (e q) ↔ ∃ x, M.mem x q ∧ e x = v)
    {P' Q' S' R' : N₁.Domain}
local_alias "target" => kpair_interpretation_l N₁ Z'.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l Z')))
local_alias "edge" => image_entry_iff_l e inj full (KP.exists_pair kp) Z'.1
local_alias "im" => image_member_l e inj full
include Z Z' inj full

theoremₛ transfer_below :
    Below_d M C S C p q ↔ Below_d N₁ (e C) (e S) (e C) (e p) (e q) :=
  ⟨fun h => ⟨(im).mpr h.1,proper Z' ((im).mpr h.1),(edge _ _ _).mp h.2.2⟩,
    fun h => ⟨(im).mp h.1,proper Z ((im).mp h.1),(edge _ _ _).mpr h.2.2⟩⟩

theoremₛ transfer_open (op : Ropen_d C S C X) : Ropen_d (e C) (e S) (e C) (e X) := by
  refine ⟨?_,?_,?_⟩
  · intro x hx
    obtain ⟨p,hp,rfl⟩ := (full _ _).mp hx
    have h := (im).mpr (op.1 _ hp).1
    exact ⟨h,proper Z' h⟩
  · intro x y hx yx xv
    obtain ⟨p,hp,rfl⟩ := (full _ _).mp hx
    obtain ⟨q,_,rfl⟩ := (full _ _).mp yx.1
    exact (im).mpr (op.2.1 p q hp ((transfer_below Z Z' e inj full).mpr yx) ((im).mp xv))
  intro x hx _ dense
  obtain ⟨p,hp,rfl⟩ := (full _ _).mp hx
  apply (im).mpr
  apply op.2.2 p hp (proper Z hp)
  intro q qp
  obtain ⟨u,uq,uv⟩ := dense _ ((transfer_below Z Z' e inj full).mp qp)
  obtain ⟨r,hr,rfl⟩ := (full _ _).mp uv
  exact ⟨r,(transfer_below Z Z' e inj full).mpr uq,hr⟩

theoremₛ transfer_principal (oc : Cond_order_d M C S C) (pr : Rpr_d C S C p X) :
    Rpr_d (e C) (e S) (e C) (e p) (e X) := by
  have op := transfer_open Z Z' e inj full pr.1
  have hp := (im).mpr (pr.1.1 p pr.2.1).1
  refine ⟨op,(im).mpr pr.2.1,?_⟩
  intro Y oy py x hx
  obtain ⟨q,hq,rfl⟩ := (full _ _).mp hx
  apply oy.2.2 _ (op.1 _ hx).1 (op.1 _ hx).2
  intro y yq
  obtain ⟨r,_,rfl⟩ := (full _ _).mp yq.1
  obtain_dep ⟨s,sr,sp⟩ := pr.dense_l zf oc hq _ ((transfer_below Z Z' e inj full).mpr yq)
  have se := (transfer_below Z Z' e inj full).mp sr
  exact ⟨e s,se,oy.2.1 _ _ hp ⟨se.1,se.2.1,(edge _ _ _).mp sp⟩ py⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation

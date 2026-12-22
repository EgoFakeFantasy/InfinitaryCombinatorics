import Formalizations.UniversalNull.LiveDenseMap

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
variable (oa : Cond_order_d M A R A) (oc : Cond_order_d M C S C)
    (pr : Projection_d pairs A R D V f) {Ω : M.Domain → Prop} (gen : Generic_d M D V D Ω)
    (map : Dmap_d C S C A R A h)
local_alias "accept" => Accepted M f Ω
variable (src : ∀ v, N₁.mem v P' ↔ ∃ p x, ent p x h ∧ accept x ∧ e p = v)
    (dst : ∀ v, N₁.mem v Q' ↔ ∃ x, M.mem x A ∧ accept x ∧ e x = v)
    (op : ∀ p q, N₁.mem (e p) P' → N₁.mem (e q) P' →
      (Entry_d N₁ (e p) (e q) S' ↔ ent p q S))
    (oq : ∀ X Y, N₁.mem (e X) Q' → N₁.mem (e Y) Q' →
      (Entry_d N₁ (e X) (e Y) R' ↔ ent X Y R))

include Z' inj full oa oc pr gen map src dst op oq in
theoremₛ live_restriction (fh : fn h C A) :
    ∃ g, Dmap_d P' S' P' Q' R' Q' g ∧
      ∀ p X, Entry_d N₁ p X g ↔ N₁.mem p P' ∧ Entry_d N₁ p X (e h) := by
  have read {a} (ha : N₁.mem (e a) Q') : accept a := by
    obtain_dep ⟨x,_,ax,eq⟩ := (dst _).mp ha
    exact inj eq ▸ ax
  refine restriction_map Z Z' e inj full fh ?_ ?_ op oq ?_ map.mono ?_ ?_
  · intro v hv
    obtain_dep ⟨p,x,px,_,eq⟩ := (src _).mp hv
    exact ⟨p,(map.domain _ _ px).1.1,eq⟩
  · intro v hv
    obtain_dep ⟨x,hx,_,eq⟩ := (dst _).mp hv
    exact ⟨x,hx,eq⟩
  · intro p x hp px
    obtain_dep ⟨q,y,qy,ay,eq⟩ := (src _).mp hp
    obtain rfl := inj eq
    exact (dst _).mpr ⟨x,(map.domain _ _ px).2.1,map.functional _ _ _ qy px ▸ ay,rfl⟩
  · intro p q x y a px qy ha ax ay
    obtain_dep ⟨r,s,rp,rq,rs,as'⟩ := live_common_image Z oa oc pr gen map (read ha) px qy ax ay
    exact ⟨r,(src _).mpr ⟨r,s,rs,as',rfl⟩,rp,rq⟩
  intro a ha
  obtain_dep ⟨p,x,px,xa,ax⟩ := live_dense_image Z oa pr gen map (read ha)
  exact ⟨p,x,(src _).mpr ⟨p,x,px,ax,rfl⟩,px,xa⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation

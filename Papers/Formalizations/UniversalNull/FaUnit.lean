import Formalizations.UniversalNull.FaRows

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
variable (od : Cond_order_d M D V D) (oc : Cond_order_d M C S C)
    (pr : Projection_d pairs C S D V f)
    {Ω : M.Domain → Prop} (gen : Generic_d M D V D Ω)
open Samples Samples.Pricing
variable (hb : M.mem b D) (top : ∀ p, M.mem p D → ent p b V)
local_alias "atD" => extension_l M zf D V D
local_alias "interp" => fun {N₁ : Structure.{u}} (zz : N₁.Models ZFC) =>
  kpair_interpretation_l N₁ zz.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l zz)))

include hw in
theoremₛ directed_order_price (od : Cond_order_d M D V D) (hb : M.mem b D)
    (res : Restricted_d M D V V)
    (dir : ∀ p, M.mem p D → ∀ q, M.mem q D → ∃ r, M.mem r D ∧ ent r p V ∧ ent r q V) :
    OrderPrice_d pairs w D V := by
  obtainₛ H,cart := ⟪w × D⟫ using pairs
  have row {n p} (hn : M.mem n w) (hp : M.mem p D) : ent n p H := by
    obtain_dep ⟨x,key⟩ := (pairs).total n p
    exact ⟨x,key,(cart _).mpr ⟨_,hn,_,hp,key⟩⟩
  obtain_dep ⟨n,_,hn⟩ := hw.1.1
  apply directed_price Z hw od res (H := H) (fun p hp => ⟨n,hn,row hn hp⟩) (fun _ hi => ⟨b,hb,row hi hb⟩)
  intro i hi p hp _ q hq _
  obtain_dep ⟨r,hr,rp,rq⟩ := dir p hp q hq
  exact ⟨r,hr,row hi hr,rp,rq⟩

include hw od oc pr hb top in
theoremₛ fa_reflect (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (back : ∀ p q i j, ent p i f → ent q j f → ent i j V → ent p q S) :
    Fa_d pairs w D V b C S f := by
  obtainₛ H,cart := ⟪w × C⟫ using pairs
  have row {n p} (hn : M.mem n w) (hp : M.mem p C) : ent n p H := by
    obtain_dep ⟨x,key⟩ := (pairs).total n p
    exact ⟨x,key,(cart _).mpr ⟨_,hn,_,hp,key⟩⟩
  obtain_dep ⟨n,_,hn⟩ := hw.1.1
  apply fa_by_rows Z hw od oc pr hb top enum onto (H := H) (fun p hp => ⟨n,hn,row hn hp⟩)
  · intro Ω gs m hm
    obtain_dep ⟨i,gi⟩ := gs.inhabited
    obtain_dep ⟨p,hp,pi⟩ := pr.2.1 i (gs.proper i gi).1
    exact ⟨p,hp,⟨i,pi,gi⟩,row hm hp⟩
  rintro Ω gs m hm p _ ⟨i,pi,gi⟩ _ q _ ⟨j,qj,gj⟩ _
  obtain_dep ⟨k,gk,ki,kj⟩ := gs.directed i j gi gj
  obtain_dep ⟨r,hr,rk⟩ := pr.2.1 k (gs.proper k gk).1
  exact ⟨r,hr,⟨k,rk,gk⟩,row hm hr,back _ _ _ _ rk pi ki,back _ _ _ _ rk qj kj⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation

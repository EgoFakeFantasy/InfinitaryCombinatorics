import Formalizations.UniversalNull.QuietCell
import Formalizations.UniversalNull.PackedTree

/-! Two ground clopens agreeing on a clopen mask have equal restrictions in the full random stage. Interpret the mask on all new branches. -/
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

open Birth

include Z hw in
theoremₛ tree_cut {N' : Structure.{u}} (ι : M.Domain → N'.Domain) (inj : Function.Injective ι)
    (all : ∀ a y, N'.mem y (ι a) ↔ ∃ t, M.mem t a ∧ ι t = y)
    (cu : Clopen_d M w P U) (ca : Clopen_d M w P X)
    (sub : ∀ x, M.mem x U → M.mem x X → M.mem x Y) {s' : N'.Domain}
    (su : InTree_d N' (ι w) (ι U) s') (sa : InTree_d N' (ι w) (ι X) s') :
    InTree_d N' (ι w) (ι Y) s' := by
  obtain_dep ⟨n,hn,dec⟩ := cu.2
  obtain_dep ⟨u,hu,ag⟩ := su _ ((image_member_l ι inj all).mpr hn)
  obtain_dep ⟨a,ha,rfl⟩ := (all _ _).mp hu
  intro k hk
  obtain_dep ⟨j,hj,rfl⟩ := (all _ _).mp hk
  obtain_dep ⟨m,hm,jm,nm⟩ := join_nat Z hw hj hn
  obtain_dep ⟨v,hv,sv⟩ := sa _ ((image_member_l ι inj all).mpr hm)
  obtain_dep ⟨b,hb,rfl⟩ := (all _ _).mp hv
  have eq := (old_agree ι inj all).mp (link (CantorMass.flip ag)
    (trim ((image_subset_iff_l ι inj all).mpr nm) sv))
  exact ⟨ι b,(image_member_l ι inj all).mpr (sub _ (dec _ ha _ (ca.1 _ hb) eq) hb),
    trim ((image_subset_iff_l ι inj all).mpr jm) sv⟩

include hw py onto stage part in
theoremₛ clopen_cut (us : ent U s Ψ) (ax : ent X x Ψ) (yy : ent Y y Ψ)
    (sub : ∀ i, M.mem i U → M.mem i X → M.mem i Y) (cut : Meet_d pairs D V x s d) :
    ent d y V := by
  have st := stage
  obtain_dep ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,ba,_,_,cm,_⟩ := st
  have oi := part_order Z ba (fun _ h => h) part
  apply reflect_order Z ba part enum onto cut.1 (cm.2 _ _ yy).2.1
  intro α ga gd
  obtain_dep ⟨Ω,gen,gb,e,Q,L,X,val,Γ,gg,eq⟩ := factor_filter Z stage enum onto part ga
  obtain_dep ⟨j,cj,all,ji⟩ := check_map_l oi zf ga gd
  obtain_dep ⟨_,_,_,_,v,_,_,read⟩ := realized_point Z hw py gen gb stage e enum onto
    part gg val ga eq gd j cj
  obtain ⟨gx,gs⟩ := (hit_meet Z ba part ga (cm.2 _ _ ax).2.1 (cm.2 _ _ us).2.1 cut).mp gd
  exact (read.2 _ _ yy).mpr (tree_cut Z hw j ji all (cm.2 _ _ us).1 (cm.2 _ _ ax).1 sub
    ((read.2 _ _ us).mp gs) ((read.2 _ _ ax).mp gx))

include hw py onto stage part in
theoremₛ clopen_mask (us : ent U s Ψ) (ax : ent X x Ψ) (yy : ent Y y Ψ)
    (same : ∀ i, M.mem i U → (M.mem i X ↔ M.mem i Y))
    (left : Meet_d pairs D V x s d) (right : Meet_d pairs D V y s e) : d = e := by
  have st := stage
  obtain_dep ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,ba,_⟩ := st
  exact ba.order.antisymm _ _ left.1 right.1
    ((right.2 _ left.1).mpr ⟨clopen_cut Z hw py enum onto stage part us ax yy
      (fun i h => (same i h).mp) left,(meet_bounds_d pairs ba.order left).2⟩)
    ((left.2 _ right.1).mpr ⟨clopen_cut Z hw py enum onto stage part us yy ax
      (fun i h => (same i h).mpr) right,(meet_bounds_d pairs ba.order right).2⟩)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation

import MixedFactor

/-! A Cohen stage matches all functions from its entire prefix, including those added by earlier non-Cohen stages. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace Guardrail.Preliminary
open Matrix Submatrix
open YesMetaZFC.SetTheory.Internal
variable {w A B C D E F G H I J K L P Q R S T U V W X Y Z' t r s u v p q x y z a b c d e f g h k l m n i j α β γ δ ν N χ o ω μ θ κ ψ ρ σ τ η ι ε ξ ζ : M.Domain}
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "ent" => Entry_d M
local_alias "func" => M.IsSetFunctionFromTo pairs
local_alias "ord" => M.IsOrdinal
local_alias "order" => Cond_order_d M
local_alias "cmp" => Cmp_d M
variable {Ω : M.Domain → Prop}
local_alias "cut" => fun a => M.mem a B ∧ Ω a
local_alias "small" => extension_l M zf B R B (fun a => M.mem a B ∧ Ω a)
local_alias "large" => extension_l M zf D V D Ω

variable {A' B' R' V' C' D' P' Q' S' T' F' G' X' Y' N' : M.Domain}
local_alias "prod" => M.IsCartesianProduct pairs
local_alias "fin" => Finite_d pairs
variable {π ℓ ν₀ ν₁ ν₂ ν₃ θ₀ θ₁ θ₂ θ₃ θ₄ θ₅ θ₆ θ₇ : M.Domain}
open Bookkeeping
local_alias "key" => Matrix.Triple_d M
variable {P₀ R₀ T₀ B₀ A₀ Q₀ F₀ V₀ D₀ G₀ S₀ W₀ U₀ J₀ K₀ X₀ Y₀ L₀ H₀ N₀ E₀ : M.Domain}
include Z in
theoremₛ section_of (i H : M.Domain) : ∃ U, ∀ y, ent i y U ↔ M.mem y H := by
  obtainₛ X,s := ⟪succₛ(i)⟫
  obtainₛ U,rect := ⟪X × H⟫ using pairs
  refine ⟨U,fun y => ⟨?_,?_⟩⟩
  · rintro ⟨p,py,hp⟩
    obtain_dep ⟨_,_,_,hy,key'⟩ := (rect p).mp hp
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M py key'
    exact hy
  intro hy
  obtain_dep ⟨p,py⟩ := pairs.total i y
  exact ⟨p,py,(rect p).mpr ⟨i,s.predecessor_mem,y,hy,py⟩⟩

include Z in
theoremₛ cohen_real {K₁ : Structure.{u}} (C₁ : K₁.Models ZFC)
    (ι : M.Domain → K₁.Domain) (inj : Function.Injective ι)
    (full : ∀ a y, K₁.mem y (ι a) ↔ ∃ z, M.mem z a ∧ ι z = y)
    (hw : M.IsOmega w) (book : Matrix.Free_d M w P Q L) {H₁ : K₁.Domain}
    (sub : K₁.MemberSubset H₁ (ι P)) (gen : Generic_d M P Q P (fun p => K₁.mem (ι p) H₁)) :
    ∃ g, K₁.IsSetFunctionFromTo (pairing C₁) g (ι w) (ι w) ∧
      ∀ f, K₁.IsSetFunctionFromTo (pairing C₁) (ι f) (ι w) (ι w) →
        Stem.Matches_d K₁ (ι w) g (ι f) := by
  have nat := image_omega_kp_l ι inj full zf (ZF.modelsKP (ZFC.models_zf_l C₁)) hw
  obtain_dep ⟨U,sec⟩ := section_of C₁ (ι w) H₁
  obtain_dep ⟨g,tune'⟩ := tune C₁ nat (ι L) U (ι w)
  have eq : (fun p => Entry_d K₁ (ι w) (ι p) U) = (fun p => K₁.mem (ι p) H₁) :=
    funext fun p => propext (sec (ι p))
  exact ⟨g,tune'.1,fun _ => matches_from Z C₁ ι inj full book
    (fun y h => sub _ ((sec y).mp h)) (eq.symm ▸ gen) tune'⟩

local_alias "prior" => extension_l M zf B' R' B' (fun a => M.mem a B' ∧ Ω a)
local_alias "partG" => fun a => M.mem a B' ∧ Ω a

variable (row : Frame pairs w α μ ν θ ρ ℓ c N b π δ L P o Y A H W E T Q B J g R t K Q₀ L₀ S F G)
include row
variable (hd : ent π D F) (hv : ent π V G)
    (gen : Generic_d M D V D Ω) (ez : (large).Models ZFC)
    (e : M.Domain → (large).Domain) (chk : ∀ a s, Check_d M b a s → Qval_d M D V D Ω s (e a))
    (full : ∀ a y, y ∈ e a ↔ ∃ z, M.mem z a ∧ e z = y)
    (inj : Function.Injective e)
include hd hv gen chk ez

theoremₛ Frame.match_prefix (hi : M.mem i π) (pick : Pick_d M S i R K t)
    (hb : ent i B' F) (hr : ent i R' G) :
    ∃ x, (large).IsSetFunctionFromTo (pairing ez) x (e w) (e w) ∧
      ∀ f, (large).IsSetFunctionFromTo (pairing ez) f (e w) (e w) →
        (∃ r, Name_d M B' r ∧ Qval_d M D V D Ω r f) → Stem.Matches_d (large) (e w) x f := by
  obtain_dep ⟨ι,h,φ,vals,all,one,align,q₀,H₀,vq,sub,filter⟩ :=
    Frame.factor Z row hd hv gen e chk hi hb hr pick
  have eq := qval_unique_l vq (vals _ _ row.ck)
  subst q₀
  have hw := image_omega_kp_l φ one all zf (ZF.modelsKP (ZFC.models_zf_l h.zfc)) row.scale.hw
  obtain_dep ⟨x,fx,win⟩ := cohen_real h.zfc ez ι h.injective h.full hw
    (image_free Z h.zfc φ one all row.book) sub filter
  rw [← align w]
  refine ⟨x,fx,?_⟩
  rintro f ff ⟨r,nr,vr⟩
  obtain_dep ⟨y,vy⟩ := name_value_l (R := R') (z := B') (U := partG) nr
  have eq := qval_unique_l (h.names _ _ vy) vr
  subst f
  exact win y ff

end Guardrail.Preliminary
end InfinitaryCombinatorics.CountableSupport

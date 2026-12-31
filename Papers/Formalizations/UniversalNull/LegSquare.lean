import Formalizations.UniversalNull.DenseSquare
import Formalizations.UniversalNull.PathReduction
import Formalizations.UniversalNull.OrbitProduct

/-! Change the lower presentation after extending the upper algebra. Strong commutation is required on every new upper point. -/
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
open Forest Insertion Samples BooleanZF Compression Support
variable {D' V' b' U' T' c' C' S' R' A' z' H' Q' g' f' : M.Domain}
variable (od : Cond_order_d M D V D) (oc : Cond_order_d M C S C)
    (pr : Projection_d pairs C S D V f)
    (hb : M.mem b D) (top : ∀ p, M.mem p D → ent p b V)
    (hc : M.mem c C) (high : ∀ p, M.mem p C → ent p c S)
    (ou : Cond_order_d M U T U) (hu : M.mem u U) (roof : ∀ p, M.mem p U → ent p u T)
    (oa : Cond_order_d M A R A) (pg : Projection_d pairs A R U T g)
    (low : ProjectSection_d pairs U T D V q L) (bc : ent b u L)
    (upper : ProjectSection_d pairs A R C S r I)
    (paid : Fa_d pairs w C S c A R r)
    (comm : ∀ x p i j, ent x p r → ent p i f → ent x j g → ent i j L)

include Z in
theoremₛ dense_identity (oa : Cond_order_d M A R A)
    (fj : fn J A A) (law : ∀ x y, ent x y J ↔ M.mem x A ∧ y = x) :
    Dmap_d A R A A R A J := by
  refine dmap_of_order_l oa (fun x hx _ => ⟨x,(law _ _).mpr ⟨hx,rfl⟩⟩) ?_ fj.1.2 ?_ ?_
  · intro x y xy
    obtain ⟨hx,rfl⟩ := (law _ _).mp xy
    exact ⟨⟨hx,proper Z hx⟩,hx,proper Z hx⟩
  · intro x y a b xa yb
    rw [((law _ _).mp xa).2,((law _ _).mp yb).2]
  exact fun x hx _ => ⟨x,x,(law _ _).mpr ⟨hx,rfl⟩,oa.refl _ hx⟩

include hw od oc pr hb top hc high ou hu roof oa pg low bc upper paid comm in
theoremₛ leg_square (enum : Nat → M.Domain) (onto : Function.Surjective enum) :
    LimitFace_d pairs D V b C S f U T A R g L I ∧
    StateSquare_d M w D V b C S f U T u A R g L I := by
  have face : LimitFace_d pairs D V b C S f U T A R g L I :=
    ⟨od,oc,pr,hb,top,⟨q,low⟩,⟨r,upper⟩,fun _ _ _ _ px =>
      comm _ _ _ _ (upper.2.2.1 _ _ px)⟩
  obtain_dep ⟨h,ph,co⟩ := Insertion.compose Z upper.1 pr
  obtain_dep ⟨B,pi,si,id⟩ := identity_section Z D V
  obtain_dep ⟨J,pj,_,law⟩ := identity_section Z A R
  have first := lift_square Z hw od oc pr hb top oa upper.1 ph co upper.2 hc high enum onto id paid
  have next := dense_square Z hw od oa ph hb top ou hu roof oa pg (dense_identity Z oa pj.1 law)
    pj.1 low.2.1 (section_regular Z od low.1 low.2) bc (by
      intro x y i j xy xi yj
      obtain rfl := ((law _ _).mp xy).2
      obtain_dep ⟨p,xp,pi⟩ := (co _ _).mp xi
      exact comm _ _ _ _ xp pi yj) enum onto
  refine ⟨face,square_chain Z hw od hb top od pi si hb top enum onto
    ou low.1 low.2 hu roof first next ?_ ?_⟩
  · intro i j
    constructor
    · exact fun ij => ⟨i,(id _ _).mpr ⟨low.2.1.input_mem_of_pairMember ij,rfl⟩,ij⟩
    rintro ⟨d,a,b⟩
    exact ((id _ _).mp a).2 ▸ b
  intro p x
  constructor
  · exact fun px => ⟨x,px,(law _ _).mpr ⟨upper.2.1.output_mem_of_pairMember px,rfl⟩⟩
  rintro ⟨d,pd,dx⟩
  exact ((law _ _).mp dx).2.symm ▸ pd

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation

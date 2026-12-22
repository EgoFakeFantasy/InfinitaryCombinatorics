import Formalizations.UniversalNull.LiftSquare
import Formalizations.UniversalNull.ChainAgreement

/-! Restrict the target of a square. The original agreement forces the intermediate condition to survive. -/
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
local_alias "valD" => Qval_d M D V D
local_alias "ezD" => preserves_zfc_l od Z
local_alias "chkD" => fun Ω (e : M.Domain → (atD Ω).Domain) =>
  ∀ x s, Check_d M b x s → Qval_d M D V D Ω s (e x)
variable (ou : Cond_order_d M U R U) (pg : Projection_d pairs U R C S g)
    (ph : Projection_d pairs U R D V h) (comp : Composite_d M g f h)
    (sec : Section_d pairs U R C S g I) (hc : M.mem c C) (high : ∀ x, M.mem x C → ent x c S)

include od oc pr hb top pg comp sec in
theoremₛ shrink_square (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (fj : fn J Y C) (along : Composite_d M J I K)
    (old : StateSquare_d M w A T a Y W k D V b U R h L K) :
    StateSquare_d M w A T a Y W k D V b C S f L J := by
  intro t nt
  obtain_dep ⟨v,u,tv,nu,agree⟩ := old t nt
  suffices CanExtend Z od w b C S f v J by
    obtain_dep ⟨s,ns,ok⟩ := choose_rating Z od pr hb top enum onto agree.1 this
    exact ⟨v,s,tv,ns,ok⟩
  intro Ω gs e chk inj full P' src H vh
  have ez := ezD gs
  obtain_dep ⟨G,vg⟩ := name_value_l (R := V) (z := D) (U := Ω) nu.1
  obtain_dep ⟨Q',dst,R',cut,large,rate⟩ := name_at Z od gs hb top nu e chk inj full vg
  obtain_dep ⟨S',res,small⟩ := mask_suborder Z ez e inj full oc src
  have op := mask_order Z ez e inj full res
  have oq := mask_order Z ez e inj full cut
  obtain_dep ⟨_,keep,F,pf,rule⟩ := quotient_projection Z od gs e inj full src op pg comp dst oq
  have cover x (hx : (atD Ω).mem x P') : ∃ a, M.mem a C ∧ e a = x := by
    obtain_dep ⟨a,ha,_,eq⟩ := (src _).mp hx
    exact ⟨a,ha,eq⟩
  obtain_dep ⟨B,adj,col⟩ := restrict_section Z ez e inj full oq keep rule sec cover op
  obtain_dep ⟨N,sub,same⟩ := restrict_rating ez small large pf adj rate
  refine ⟨N,⟨S',res,small,sub⟩,?_⟩
  intro x y r xy xr
  obtain_dep ⟨a,d,ad,rfl,rfl⟩ := image_entry_pull_l kp ez.1 e inj full xy
  obtain_dep ⟨p,_,dp⟩ := sec.1.2.2 _ (fj.output_mem_of_pairMember ad)
  have edge := image_entry_iff_l e inj full (KP.exists_pair kp) ez.1
  have ap := (edge _ _ _).mp ((along _ _).mpr ⟨d,ad,dp⟩)
  obtain_dep ⟨s,ps,rs⟩ := read_agreement Z od hb top agree _ gs e chk inj full _ _ vh vg _ _ _ ap xr
  have hd := (keep _ _ (sec.2.1 _ _ dp)).mp (rating_mem ez rate ps)
  exact ⟨s,(same _ _ ((col _ _).mpr ⟨hd,(edge _ _ _).mp dp⟩) _).mpr ps,rs⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation

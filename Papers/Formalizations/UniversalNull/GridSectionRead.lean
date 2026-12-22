import Formalizations.UniversalNull.GridSection
import Formalizations.UniversalNull.GridFibreMap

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
open Samples
local_alias "im" => image_member_l e inj full
include inj full
variable (od : Cond_order_d M D V D) (oc : Cond_order_d M C S C) (ou : Cond_order_d M U T U)
    (pr : Projection_d pairs C S D V f) (right : Projection_d pairs U T D V g)
    (grid : Grid_d M C S U T f g X R)
    (co : ∀ x u, ent x u h ↔ M.mem x X ∧ ∃ p, KPair_d M x p u)
    {Ξ : M.Domain → Prop} (gg : Generic_d M U T U Ξ) {Γ : N₁.Domain}
    (trace : ∀ y, N₁.mem y Γ ↔ ∃ p, Ξ p ∧ e p = y)
variable {X' Y' F' : N₁.Domain}
    (cuts : FibreOrders_d N₁ (e C) (e U) (e X) (e f) (e g) (e V) Γ X' Y' F')

include Z' od pr co trace cuts gg in
theoremₛ grid_section_read (sec : Section_d pairs U T D V g L)
    (col : LeftColumn_d M C f L I) (fi : fn I C X) :
    ∀ p x, N₁.mem p Y' → Entry_d N₁ p x (e I) → Entry_d N₁ x p F' := by
  have dst := grid_old_quotient Z Z' e inj full pr trace cuts
  have src := grid_new_quotient Z Z' e inj full co trace cuts
  intro y z hy yz
  obtain_dep ⟨p,x,px,rfl,rfl⟩ := image_entry_pull_l kp Z'.1 e inj full yz
  obtain_dep ⟨_,i,a,pi,ia,xa⟩ := (col _ _).mp px
  obtain_dep ⟨q,_,⟨j,qj,gj⟩,eq⟩ := (dst _).mp hy
  obtain rfl := inj eq
  obtain rfl := pr.1.1.2 _ _ _ pi qj
  have ga : Ξ a := by
    have pull : Pull_generic_d M L Ξ i := (section_pull Z od sec gg).symm ▸ gj
    obtain ⟨b,ib,gb⟩ := pull
    exact sec.1.1.2 _ _ _ ib ia ▸ gb
  have hx := fi.output_mem_of_pairMember px
  have inX := (src _).mpr ⟨x,hx,⟨a,(co _ _).mpr ⟨hx,_,xa⟩,ga⟩,rfl⟩
  exact (cuts.2.2 _ _).mpr ⟨inX,e a,(trace _).mpr ⟨a,ga,rfl⟩,image_kpair_l e full xa⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation

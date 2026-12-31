import Formalizations.UniversalNull.PrincipalPoints
import Formalizations.UniversalNull.PositiveSection
import Formalizations.UniversalNull.PointMaps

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
variable (hb : M.mem b D) (top : ∀ p, M.mem p D → ent p b V)
local_alias "atD" => extension_l M zf D V D
local_alias "interp" => fun {N₁ : Structure.{u}} (zz : N₁.Models ZFC) =>
  kpair_interpretation_l N₁ zz.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l zz)))
local_alias "valD" => Qval_d M D V D
local_alias "ezD" => preserves_zfc_l od Z
local_alias "chkD" => fun Ω (e : M.Domain → (atD Ω).Domain) =>
  ∀ x s, Check_d M b x s → Qval_d M D V D Ω s (e x)

include od hb top in
theoremₛ points_after (reg : Regular_d M D V B T z) (alg : BooleanZF.Cba_d pairs B T z)
    (pos : ∀ x, M.mem x U ↔ M.mem x B ∧ x ≠ z) (map : Dmap_d C S C D V D F) :
    ∃ h, PointMap_d pairs C S U T D h ∧
      ∀ x y i, ent x y F → (ent x i h ↔ Rpr_d D V D y i) := by
  obtain_dep ⟨k,_,fk,dk,law⟩ := principal_points Z od hb top reg pos
  obtain ⟨ou,_,roof⟩ := positive_opens Z hb reg alg pos
  obtainₛ h,fh,read := ⟪x ∈ C ↦ i ∈ U | ∃ y, entry_sat_l(x,y,F) ∧ entry_sat_l(y,i,k)⟫ using pairs
  case total =>
    intro x hx
    obtain_dep ⟨y,xy⟩ := map.total _ hx (proper Z hx)
    obtain_dep ⟨i,_,yi⟩ := fk.2.2 _ (map.domain _ _ xy).2.1
    exact ⟨i,y,xy,yi⟩
  case unique =>
    rintro x _ i j ⟨y,xy,yi⟩ ⟨u,xu,uj⟩
    obtain rfl := map.functional _ _ _ xy xu
    exact fk.1.2 _ _ _ yi uj
  case bound => exact fun _ _ _ ⟨_,_,yi⟩ => fk.output_mem_of_pairMember yi
  have comp : Composite_d M F k h :=
    fun x i => (read _ _).trans ⟨fun a => a.2,fun ⟨y,xy,yi⟩ => ⟨(map.domain _ _ xy).1.1,y,xy,yi⟩⟩
  refine ⟨h,(point_map_iff Z ou roof).mpr ⟨fh,compose_dense ou map dk comp⟩,?_⟩
  intro x y i xy
  constructor
  · intro xi
    obtain_dep ⟨u,xu,ui⟩ := (comp _ _).mp xi
    exact (map.functional _ _ _ xu xy) ▸ law _ _ ui
  intro rpr
  obtain_dep ⟨j,_,yj⟩ := fk.2.2 _ (map.domain _ _ xy).2.1
  have rp := law _ _ yj
  have eq := Z.1.eq_of_same_members j i fun v =>
    ⟨rp.2.2 _ rpr.1 rpr.2.1 v,rpr.2.2 _ rp.1 rp.2.1 v⟩
  exact (comp _ _).mpr ⟨y,xy,eq ▸ yj⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation

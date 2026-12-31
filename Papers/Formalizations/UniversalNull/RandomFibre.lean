import Formalizations.UniversalNull.AdjointRead
import Formalizations.UniversalNull.ReadCoupled
import Formalizations.UniversalNull.CoupledRate
import Formalizations.UniversalNull.RandomTransfer
import Formalizations.UniversalNull.PositiveGround

/-! Read the disintegration on the actual projected fibre. Each nonzero old Boolean value survives, with the prescribed charge. -/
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
variable (reg : Regular_d M D V B T z) (alg : BooleanZF.Cba_d pairs B T z)
    (pos : ∀ x, M.mem x U ↔ M.mem x B ∧ x ≠ z) (ord : Cond_order_d M U T U)
    {Ξ : M.Domain → Prop} (gg : Generic_d M U T U Ξ)
variable (big : BooleanZF.Cba_d pairs A R z) (hom : BooleanZF.Cbh_d pairs B T z A R z L)
    (raw : ∀ p, M.mem p C ↔ M.mem p A ∧ p ≠ z) (pg : Projection_d pairs C R U T g)
    (adj : ∀ p x, ent p x g ↔ M.mem p C ∧ BooleanZF.Badj_d pairs B T A R L p x)
open Samples.Disintegration Samples.Mesh RandomInput
variable (left : BooleanZF.Cbh_d pairs K J z A R z F)
    (mono : ∀ X Y y, ent X y F → ent Y y F → X = Y)
    (rect : PositiveRect_d pairs A R z F L)

include od hb top reg alg pos ord gg big hom raw pg adj left mono rect in
theoremₛ random_fibre (gc : Ξ c)
    (fc : ForcesCoupled_d M D V b w B A R z L P) (fst : FirstGraph_d M F σ P)
    (e : M.Domain → (extension_l M zf U T U Ξ).Domain)
    (chk : ∀ x s, Check_d M c x s → Qval_d M U T U Ξ s (e x))
    (inj : Function.Injective e)
    (full : ∀ x y, (extension_l M zf U T U Ξ).mem y (e x) ↔ ∃ p, M.mem p x ∧ e p = y)
    {Q' : (extension_l M zf U T U Ξ).Domain}
    (src : ∀ y, (extension_l M zf U T U Ξ).mem y Q' ↔ ∃ p, M.mem p C ∧ Accepted M g Ξ p ∧ e p = y) :
    ∃ H, RatedOn_d (interp (preserves_zfc_l ord Z gg)) (e w) Q' (e R) H ∧
      ∀ Y y r, ent Y y F → Y ≠ z → ent Y r σ →
        ∃ s, Entry_d (extension_l M zf U T U Ξ) (e y) s H ∧
          ValueEq_d (extension_l M zf U T U Ξ) (e r) s := by
  obtain_dep ⟨Ω,gen,read,iso⟩ := positive_ground Z od hb top reg alg pos ord gg gc e chk
  have ez := preserves_zfc_l ord Z gg
  obtain_dep ⟨Γ,trace,cp⟩ := coupled_over Z od gen hb top fc ez e iso
  obtain_dep ⟨Q,H,quot,rate,want⟩ := coupled_rate ez (Birth.checked_algebra Z ez e inj full big) cp
  have live := quotient_read Z ez e inj full trace quot
  have eq : Q' = Q := ez.1.eq_of_same_members _ _ fun y => (src y).trans
    (adjoint_read Z od gen reg alg big hom raw pg adj read e live y).symm
  subst Q'
  refine ⟨H,rate,?_⟩
  intro Y y r yy nz yr
  have yp := (fst _ _).mpr ⟨Y,yy,yr⟩
  have hy := left.function.output_mem_of_pairMember yy
  have ny : y ≠ z := fun eq => nz (mono _ _ _ yy (eq.symm ▸ left.zero))
  refine want _ _ ((image_entry_iff_l e inj full (KP.exists_pair kp) ez.1 _ _ _).mp yp)
    ((live _).mpr ⟨y,hy,ny,rfl,?_⟩)
  intro X x _ hit xx
  obtain_dep ⟨p,_,hp⟩ := hit
  have nx : X ≠ z := fun eq => reg.2.1 p (eq ▸ hp)
  obtain_dep ⟨m,meet⟩ := big.meet _ _ (hom.function.output_mem_of_pairMember xx) hy
  have nm : m ≠ z := fun eq => rect _ _ _ _ xx yy nx nz (eq ▸ meet)
  have below := BooleanZF.meet_bounds_d pairs big.order meet
  exact ⟨m,⟨meet.1,nm,below.2⟩,below.1⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation

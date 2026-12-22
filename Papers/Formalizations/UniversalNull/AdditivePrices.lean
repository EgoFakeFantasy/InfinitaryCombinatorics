import Formalizations.UniversalNull.DenseDifferences
import Formalizations.UniversalNull.PriceDifference

/-! Cancellation for box-restricted integrals of arbitrary equal total mass, including zero. -/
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
open BooleanZF Compression Birth Samples RandomInput
variable (hw : M.IsOmega w) (alg : Cba_d pairs B S z)
local_alias "meetB" => Meet_d pairs B S
local_alias "negB" => fun x => Imp_d pairs B S x z
local_alias "supB" => Bsup_d pairs B S
open Samples.Mesh Samples.Pricing Forest Insertion
variable {N₀ : Structure.{u}} (Z' : N₀.Models ZFC) (ι : M.Domain → N₀.Domain)
    (inj : Function.Injective ι) (all : ∀ q v, N₀.mem v (ι q) ↔ ∃ x, M.mem x q ∧ ι x = v)
    (nat : N₀.IsOmega (ι w)) {f' g' s' t' : N₀.Domain}
local_alias "tar" => kpair_interpretation_l N₀ (And.left Z') (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l Z')))
local_alias "edge" => image_entry_iff_l ι inj all (KP.exists_pair kp) Z'.1
local_alias "im" => image_member_l ι inj all
open Samples.Average
local_alias "arr" => Entry_d N₀

/-- A charge restricted to a box has total mass at most one. Only sums of
old disjoint events will be used. -/
def AdditivePrices (w B S z : M.Domain) (f : N₀.Domain) : Prop :=
  (∀ x, M.mem x B → ∃ r, arr (ι x) r f) ∧
  (∀ x r, arr (ι x) r f → UnitReal_d tar (ι w) r) ∧
  ∀ x y v r s t, arr (ι x) r f → arr (ι y) s f → arr (ι v) t f →
    meetB x y z → Join_d pairs B S x y v → RealSum_d tar (ι w) r s t

def PriceBound (N : Structure.{u}) (f g x : N.Domain) : Prop :=
  ∀ r s, Entry_d N x r f → Entry_d N x s g → ValueLE_d N r s

variable (pf : AdditivePrices Z Z' ι w B S z f') (pg : AdditivePrices Z Z' ι w B S z g')
local_alias "leAt" => PriceBound N₀ f' g'
local_alias "equalAt" => EqualPrice_d N₀ f' g'

include hw alg nat pf in
theoremₛ additive_mono (hx : M.mem x B) (hy : M.mem y B)
    (xr : arr (ι x) s' f') (ys : arr (ι y) t' f') (xy : ent x y S) :
    ValueLE_d N₀ s' t' := by
  obtain_dep ⟨n,neg⟩ := alg.imp _ _ hx alg.bot_mem
  obtain_dep ⟨d,m⟩ := alg.meet _ _ hy neg.1
  obtain ⟨dis,join⟩ := divide_event Z hw alg.toBoolean_d hy hx neg
    (meet_comm_d pairs (meet_of_le_l pairs alg.order hx hy xy)) m
  obtain_dep ⟨a,da⟩ := pf.1 _ m.1
  have sum := pf.2.2 _ _ _ _ _ _ xr da ys dis join
  apply from_error (pf.2.1 _ _ xr) (pf.2.1 _ _ ys) (1+1 : Mesh Z' nat)
  intro n
  exact le_trans (le_add_of_nonneg_right (Mesh.nonneg _))
    (sum_error (pf.2.1 _ _ xr) (pf.2.1 _ _ da) (pf.2.1 _ _ ys) sum n).1

include hw alg nat pf pg in
theoremₛ subtract_bound (hx : M.mem x B) (hy : M.mem y B) (yx : ent y x S)
    (neg : Imp_d pairs B S y z n) (m : meetB x n d)
    (bx : leAt (ι x)) (byy : PriceBound N₀ g' f' (ι y)) :
    leAt (ι d) := by
  obtain ⟨dis,join⟩ := divide_event Z hw alg.toBoolean_d hx hy neg
    (meet_comm_d pairs (meet_of_le_l pairs alg.order hy hx yx)) m
  intro u v du dv
  obtain_dep ⟨a,xa⟩ := pf.1 _ hx
  obtain_dep ⟨b,xb⟩ := pg.1 _ hx
  obtain_dep ⟨r,yr⟩ := pf.1 _ hy
  obtain_dep ⟨s,ys⟩ := pg.1 _ hy
  exact Laws.cancel_mass Z' nat (pf.2.1 _ _ yr) (pf.2.1 _ _ du) (pf.2.1 _ _ xa)
    (pg.2.1 _ _ ys) (pg.2.1 _ _ dv) (pg.2.1 _ _ xb)
    (pf.2.2 _ _ _ _ _ _ yr du xa dis join) (pg.2.2 _ _ _ _ _ _ ys dv xb dis join)
    (byy _ _ ys yr) (bx _ _ xa xb)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation

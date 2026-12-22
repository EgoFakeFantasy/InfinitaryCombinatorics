import Formalizations.UniversalNull.DynkinAlgebra
import Formalizations.UniversalNull.CheckedBoolean
import Formalizations.UniversalNull.ChargeKernel
import Formalizations.UniversalNull.LawOrder
import Formalizations.UniversalNull.VoterLaw

/-! Two charges on the checked algebra agree on a directed join once they agree on the entire original family and respect those joins. -/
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
variable (pf : Charge_d tar (ι w) (ι B) (ι S) (ι z) f')
    (pg : Charge_d tar (ι w) (ι B) (ι S) (ι z) g')

variable (M : Structure.{u}) in
set_predicate EqualPrice_d / equalPrice_m (f g x) in M :=
  ⟪∀ r s, entry_sat_l(x,r,f) → entry_sat_l(x,s,g) → valueEq_sat_l(r,s)⟫

/-- Continuity is tested on directed systems from the source model only. -/
def ContinuousPrices (w B S : M.Domain) (f : N₀.Domain) : Prop :=
  ∀ I, M.MemberSubset I B → Rising_d M I S → ∀ x, supB I x →
    ∀ r t, Entry_d N₀ (ι x) r f → UnitReal_d tar (ι w) t →
      (∀ y, M.mem y I → ∃ s, Entry_d N₀ (ι y) s f ∧ ValueLE_d N₀ s t) → ValueLE_d N₀ r t

variable (cf : ContinuousPrices Z Z' ι w B S f') (cg : ContinuousPrices Z Z' ι w B S g')
include inj all pf pg nat

theoremₛ both_full (top : supB B x) : EqualPrice_d N₀ f' g' (ι x) := by
  intro r s xr xs
  have full : ∀ v, N₀.mem v (ι B) → Entry_d N₀ v (ι x) (ι S) := by
    intro v hv
    obtain_dep ⟨a,ha,rfl⟩ := (all _ _).mp hv
    exact (edge _ _ _).mp (top.2.1 _ ha)
  apply from_near (pf.2.1 _ _ xr).1 (pg.2.1 _ _ xs).1 (0 : Mesh Z' nat)
  intro m
  have he := (pf.2.1 _ _ xr).2.2 full _ _ (digit_entry (pf.2.1 _ _ xr).1 m)
  have he' := (pg.2.1 _ _ xs).2.2 full _ _ (digit_entry (pg.2.1 _ _ xs).1 m)
  rw [Mesh.ext he,Mesh.ext he']
  exact Near.refl _

include alg cf cg in
theoremₛ both_sup (sub : M.MemberSubset I B) (dir : Rising_d M I S) (sup : supB I x)
    (eq : ∀ y, M.mem y I → EqualPrice_d N₀ f' g' (ι y)) :
    EqualPrice_d N₀ f' g' (ι x) := by
  have ba := (boolean_iff Z').mp (transfer_finite_boolean Z Z' ι inj all alg)
  intro r t xr xt
  have hr := (pf.2.1 _ _ xr).1
  have ht := (pg.2.1 _ _ xt).1
  refine ⟨cf _ sub dir _ sup _ _ xr ht ?_,cg _ sub dir _ sup _ _ xt hr ?_⟩
  · intro y hy
    obtain_dep ⟨s,_,ys⟩ := pf.1.choose_spec.2.2.2 _ ((im).mpr (sub y hy))
    obtain_dep ⟨a,_,ya⟩ := pg.1.choose_spec.2.2.2 _ ((im).mpr (sub y hy))
    exact ⟨s,ys,value_trans Z' (pf.2.1 _ _ ys).1 (pg.2.1 _ _ ya).1 ht
      (eq _ hy _ _ ys ya).1 (weak_mono Z' nat ba pg ya xt ((edge _ _ _).mp (sup.2.1 _ hy))) nat⟩
  intro y hy
  obtain_dep ⟨s,_,ys⟩ := pf.1.choose_spec.2.2.2 _ ((im).mpr (sub y hy))
  obtain_dep ⟨a,_,ya⟩ := pg.1.choose_spec.2.2.2 _ ((im).mpr (sub y hy))
  exact ⟨a,ya,value_trans Z' (pg.2.1 _ _ ya).1 (pf.2.1 _ _ ys).1 hr
    (eq _ hy _ _ ys ya).2 (weak_mono Z' nat ba pf ys xr ((edge _ _ _).mp (sup.2.1 _ hy))) nat⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation

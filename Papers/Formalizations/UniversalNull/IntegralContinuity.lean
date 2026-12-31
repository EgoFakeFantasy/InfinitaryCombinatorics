import Formalizations.UniversalNull.DirectedApproximation
import Formalizations.UniversalNull.CheckedFloor
import Formalizations.UniversalNull.AccurateColumns

/-! An iterated integral is continuous on old directed joins provided the first marginal is continuous there and the second table has ground approximation data. -/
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

open Samples.Average Samples.Disintegration
variable (base : Forest.Regular_d M D R B S z) (ba : Cba_d pairs A E o)
    (approx : DirectedApproximation_d pairs w D B S A E T)
    (cf : ContinuousPrices Z Z' ι w B S f')
    (pf : Charge_d tar (ι w) (ι B) (ι S) (ι z) f')
    (pg : Charge_d tar (ι w) (ι A) (ι E) (ι o) g')
    (integral : SectionIntegral_d tar (ι w) (ι B) (ι S) (ι z) f' (ι T) g')

include hw base ba approx inj all nat cf pf pg integral in
theoremₛ integral_continuity : ContinuousPrices Z Z' ι w A E g' := by
  intro I ia dir x sx r t xr ht bound
  have hr := (pg.2.1 _ _ xr).1
  by_cases inh : ∃ y, M.mem y I
  · obtain_dep ⟨J,L,H,F,pan,tr,ultra,agree,cols⟩ := integral
    obtain_dep ⟨f,col,mr⟩ := cols _ _ xr
    have op := checked_opens Z Z' ι inj all base
    apply from_error hr ht (((1+1)+(1+1)+(1+1)+1)+1 : Mesh Z' nat)
    intro m
    obtain_dep ⟨n,rfl⟩ := move_onto Z Z' ι inj all hw nat m
    let q := move Z Z' ι inj all hw nat n
    obtain_dep ⟨G,gb,rg,sg,inh',acc⟩ := approx I ia dir inh x sx _ n.mem
    have top : ∀ a, M.mem a B → ent a D S := fun a ha => (base.2.2 _ _).mpr
      ⟨ha,sg.1,fun _ h => (((base.1 _).mp ha).1 _ h).1⟩
    obtain_dep ⟨U,hu,u,uu,real,large⟩ :=
      approach_full Z Z' ι inj all nat pf cf gb rg sg inh' top q
    obtain_dep ⟨y,hy,ay⟩ := acc U hu
    obtain_dep ⟨s,ys,le⟩ := bound y hy
    obtain_dep ⟨g,col',ms⟩ := cols _ _ ys
    obtain_dep ⟨_,_,_,ff,lim⟩ := limits_exist Z' nat ultra (ι B) F
    obtain_dep ⟨v,_,uv⟩ := ff.2.2 _ ((im).mpr (gb _ hu))
    have est := accurate_means Z' nat tr ultra op pan col col' mr ms q
      (checked_accuracy Z Z' ι inj all ay) (lim _ _ uv) real
      (agree _ _ _ uu (lim _ _ uv)).1 large
    have hs := (pg.2.1 _ _ ys).1
    rw [add_comm ((1+1)+(1+1)+(1+1)+1),← add_assoc]
    exact le_trans est (add_le_add_left ((value_le hs ht).mp le q) _)
  have e : x = o := ba.order.antisymm x o sx.1 ba.bot_mem
    (sx.2.2 o ba.bot_mem (fun _ h => (inh ⟨_,h⟩).elim)) (ba.bot_le _ sx.1)
  apply Laws.lower_zero Z' nat hr ht
  rintro ⟨n,k,nk,i,hi⟩
  exact (pg.2.1 _ _ xr).2.1 (congrArg ι e) _ _ nk i hi

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation

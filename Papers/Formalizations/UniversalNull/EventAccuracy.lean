import Formalizations.UniversalNull.EventOperations
import Formalizations.UniversalNull.VoterPrice
import Formalizations.UniversalNull.ExhaustiveProbability

/-! A grid comparison for events agreeing off a cheap open set. The
bound in grid units is independent of the (internal) denominator. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.RandomInput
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
open InfinitaryCombinatorics.Formalizations.UniversalNull.Samples
open Mesh Birth
open Samples.Disintegration
open YesMetaZFC.SetTheory.Internal

variable (hw : M.IsOmega w) (random : Full_d pairs w P D V)
    (reg : Forest.Regular_d M D V B S z) (alg : BooleanZF.Cba_d pairs B S z)
    (data : CellPrice_d pairs w P D B S z g)
include hw random reg alg data

omit alg in
theoremₛ controlled_cell : Controlled Z hw P D B g := by
  obtain ⟨pr,_,I,L,H,F,tr,pan,vote,tail,ultra,sub,lim⟩ := data
  intro a X ha mx rep m cheap r k ar mk
  by_cases zero : a = z
  · exact (pr.2.1 _ _ ar).2.1 zero _ _ mk
  exact small_digit Z hw random reg pan vote tr tail ultra sub pr lim ha rep
    (positive_representative Z hw random reg zero mx rep) m cheap ar mk

theoremₛ small_remainder (mx : Meas_d pairs w P X) (my : Meas_d pairs w P Y)
    (xa : Represents_d pairs w P D X a) (yb : Represents_d pairs w P D Y b)
    (ar : ent a r g) (bs : ent b s g) (m : Mesh Z hw)
    (cheap : Error_d pairs w P (m+1+1+1+1).val U)
    (sub : M.MemberSubset Y X) (out : ∀ x, M.mem x X → ¬ M.mem x U → M.mem x Y) :
    Near (digit (data.1.2.1 _ _ ar).1 m) (digit (data.1.2.1 _ _ bs).1 m) (1+1) := by
  obtainₛ T,diff := ⟪x ∈ X | x ∉ Y⟫
  have mt := meas_diff Z hw random.2.1.1 mx my diff
  obtain ⟨c,op,tc⟩ := event_of_meas Z hw random mt
  have cb := (reg.1 _).mpr op
  obtain ⟨_,_,fg⟩ := data.1.1
  have ab := fg.input_mem_of_pairMember ar
  have bb := fg.input_mem_of_pairMember bs
  obtain ⟨t,_,ct⟩ := fg.2.2 c cb
  have ht := (data.1.2.1 _ _ ct).1
  have dis := events_disjoint Z hw random reg alg bb cb yb tc (fun x xy xt => ((diff _).mp xt).2 xy)
  have un := events_join Z hw random reg alg bb cb ab my mt mx yb tc xa (by
    intro x
    rw [diff]
    exact ⟨fun h => or_iff_not_imp_left.mpr fun e => ⟨h,e⟩,
      fun h => h.elim (sub x) And.left⟩)
  have close := sum_error (data.1.2.1 _ _ bs).1 ht (data.1.2.1 _ _ ar).1
    (data.1.2.2 _ _ _ _ _ _ bs ct ar dis un) m
  have bound : Bound_d pairs w P (m+1+1+1+1).val T := by
    intro i hi
    obtain ⟨E,ee,_⟩ := empty_error Z hw P i
    refine ⟨E,U,ee,cheap,?_⟩
    intro x xt _
    obtain ⟨xx,xy⟩ := (diff _).mp xt
    exact Classical.byContradiction (fun xu => xy (out x xx xu))
  have zero : digit ht m = 0 := Pricing.mesh_zero Z
    (controlled_cell Z hw random reg data c T cb mt tc m bound _ _ ct (digit_entry ht m))
  rw [zero,add_zero] at close
  exact close.symm

theoremₛ event_accuracy (mx : Meas_d pairs w P X) (my : Meas_d pairs w P Y)
    (xa : Represents_d pairs w P D X a) (yb : Represents_d pairs w P D Y b)
    (ar : ent a r g) (bs : ent b s g) (m : Mesh Z hw)
    (cheap : Error_d pairs w P (m+1+1+1+1).val U) (out : CantorMass.Outside_d M U X Y) :
    Near (digit (data.1.2.1 _ _ ar).1 m) (digit (data.1.2.1 _ _ bs).1 m) ((1+1)+(1+1)) := by
  obtainₛ T,cut := ⟪x ∈ X | x ∈ Y⟫
  have mt := measurable_inter Z hw random.2.1.1 mx my cut
  obtain ⟨c,op,tc⟩ := event_of_meas Z hw random mt
  obtain ⟨_,_,fg⟩ := data.1.1
  obtain ⟨t,_,ct⟩ := fg.2.2 c ((reg.1 _).mpr op)
  exact (small_remainder Z hw random reg alg data mx mt xa tc ar ct m cheap
    (fun _ h => ((cut _).mp h).1) (fun x xx xu => (cut _).mpr ⟨xx,(out x xu).mp xx⟩)).trans
    (small_remainder Z hw random reg alg data my mt yb tc bs ct m cheap
      (fun _ h => ((cut _).mp h).2) (fun x xy xu => (cut _).mpr ⟨(out x xu).mpr xy,xy⟩)).symm

end InfinitaryCombinatorics.Formalizations.UniversalNull.RandomInput

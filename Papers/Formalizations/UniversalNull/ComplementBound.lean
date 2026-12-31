import Formalizations.UniversalNull.GridSum
import Formalizations.UniversalNull.OccurrenceName
import Formalizations.UniversalNull.MissingCover

/-! Pass to the complementary event, then remove the two rounding
errors by using arbitrarily fine internal grids. -/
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

include hw random reg alg in
theoremₛ complement_classes (ab : M.mem a B) (bb : M.mem b B)
    (mx : Meas_d pairs w P X) (diff : ∀ x, M.mem x Y ↔ M.mem x P ∧ ¬ M.mem x X)
    (xa : Represents_d pairs w P D X a) (yb : Represents_d pairs w P D Y b) :
    BooleanZF.Meet_d pairs B S a b z ∧ BooleanZF.Join_d pairs B S a b D := by
  have db := (reg.1 D).mpr (Forest.full_open Z D V)
  have top {t} (ht : M.mem t B) : ent t D S :=
    (reg.2.2 _ _).mpr ⟨ht,db,fun _ h => (((reg.1 _).mp ht).1 _ h).1⟩
  have inc := random.2.1.2.2.2.1
  constructor
  · obtain ⟨d,m⟩ := alg.meet _ _ ab bb
    suffices d = z from this ▸ m
    apply Classical.byContradiction
    intro nz
    obtain ⟨T,td⟩ := Insertion.nonempty_open Z reg nz
    obtain ⟨ta,tb⟩ := (ropen_meet_values_l zf reg.1 reg.2.2 alg.toBoolean_d ab bb m T).mp td
    obtain ⟨hd,hx⟩ := (xa _).mp ta
    obtain ⟨x,xx,xy⟩ := common_point Z hw random hd hx ((yb _).mp tb).2
    exact ((diff x).mp xy).2 xx
  refine ⟨db,?_⟩
  intro c cb
  refine ⟨fun dc => ⟨alg.order.trans _ _ _ ab db cb (top ab) dc,
    alg.order.trans _ _ _ bb db cb (top bb) dc⟩,?_⟩
  rintro ⟨ac,bc⟩
  refine (reg.2.2 _ _).mpr ⟨db,cb,?_⟩
  intro T td
  apply ((reg.1 _).mp cb).2.2 T td (Insertion.proper Z td)
  intro W wt
  have mw := ((random.1 _).mp wt.1).1
  obtainₛ U,cut := ⟪x ∈ W | x ∈ X⟫
  by_cases nu : Null_d pairs w P U
  · have wy : Almost_d pairs w P W Y := by
      refine (almost_null Z mw.1 (A := U) ?_).mpr nu
      intro x
      refine (cut x).trans (and_congr_right fun xw => ?_)
      exact ⟨fun xx xy => ((diff x).mp xy).2 xx,fun no =>
        Classical.byContradiction fun e => no ((diff _).mpr ⟨mw.1 _ xw,e⟩)⟩
    exact ⟨W,below_refl_l random.2.2.1 wt.1 wt.2.1,
      ((reg.2.2 _ _).mp bc).2.2 _ ((yb W).mpr ⟨wt.1,wy⟩)⟩
  have ud := (random.1 U).mpr ⟨measurable_inter Z hw random.2.1.1 mw mx cut,nu⟩
  exact ⟨U,⟨ud,Insertion.proper Z ud,(inc U ud W wt.1).mpr (fun _ h => ((cut _).mp h).1)⟩,
    ((reg.2.2 _ _).mp ac).2.2 _ ((xa U).mpr
      ⟨ud,almost_incl Z hw P fun _ h => ((cut _).mp h).2⟩)⟩

theoremₛ complement_bound {hw : M.IsOmega w} (hr : UnitReal_d pairs w r)
    (hs : UnitReal_d pairs w s) (ht : UnitReal_d pairs w t) (add : RealSum_d pairs w r s t)
    (one : ∀ q : Mesh Z hw, digit ht q = q) {a b d : Mesh Z hw} (split : d = a+b)
    (other : ∀ q : Mesh Z hw, digit hs q * d ≤ q*b) (p : Mesh Z hw) :
    p*a ≤ (digit hr p + 1)*d := by
  apply remove_error ((1+1)*d*p)
  intro q
  have hi := (sum_error hr hs ht add q).2
  rw [one] at hi
  have le := mul_le_mul_of_nonneg_right hi d.nonneg
  rw [add_mul,add_mul,show q*d = q*a+q*b by rw [split,mul_add]] at le
  have reduced : q*a ≤ digit hr q*d + (1+1)*d := by
    refine le_of_add_le_add_right (show q*a+q*b ≤ digit hr q*d+(1+1)*d+q*b from ?_)
    rw [add_right_comm (digit hr q*d)]
    exact le_trans le (add_le_add_left (add_le_add_right (other q) _) _)
  calc
    _ = q*a*p := by ac_rfl
    _ ≤ (digit hr q*d+(1+1)*d)*p := mul_le_mul_of_nonneg_right reduced p.nonneg
    _ = digit hr q*p*d+(1+1)*d*p := by rw [add_mul,mul_right_comm (digit hr q)]
    _ ≤ (digit hr p+1)*q*d+(1+1)*d*p :=
      add_le_add_left (mul_le_mul_of_nonneg_right (coherent hr q p) d.nonneg) _
    _ = _ := by rw [mul_right_comm (digit hr p+1)]

end InfinitaryCombinatorics.Formalizations.UniversalNull.RandomInput

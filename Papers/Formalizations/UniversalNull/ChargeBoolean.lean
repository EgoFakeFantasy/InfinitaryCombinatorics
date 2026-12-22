import Formalizations.UniversalNull.ChargeSplit

/-! Boolean operations follow from preservation of disjoint decompositions. -/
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

variable (hw : M.IsOmega w) (src : BooleanZF.Cba_d pairs B S z)
    (bare : BooleanZF.Boolean_d pairs B S z)
    (dst : BooleanZF.Cba_d pairs A R o)
    (pg : Probability_d pairs w B S z g) (pf : Probability_d pairs w A R o f)
    (ff : fn L B A)
    (mono : ∀ X Y x y, ent X x L → ent Y y L → ent X Y S → ent x y R)
    (apart : ∀ X Y x y, ent X x L → ent Y y L → BooleanZF.Meet_d pairs B S X Y z →
      BooleanZF.Meet_d pairs A R x y o)
    (margin : ∀ X x r s, ent X x L → ent X r g → ent x s f → ValueEq_d M r s)

section
include hw bare dst pg pf ff mono apart margin

theoremₛ charged_meet_finite (xx : ent X x L) (yy : ent Y y L) (wu : ent W u L)
    (m : BooleanZF.Meet_d pairs B S X Y W) : BooleanZF.Meet_d pairs A R x y u := by
  have hx := ff.input_mem_of_pairMember xx
  have hy := ff.input_mem_of_pairMember yy
  have xa := ff.output_mem_of_pairMember xx
  have ya := ff.output_mem_of_pairMember yy
  have ua := ff.output_mem_of_pairMember wu
  obtain ⟨wx,wy⟩ := BooleanZF.meet_bounds_d pairs bare.order m
  obtain ⟨N,neg⟩ := bare.imp _ _ hy bare.bot_mem
  obtain ⟨E,xe⟩ := bare.meet _ _ hx neg.1
  obtain ⟨dis,join⟩ := divide_event Z hw bare hx hy neg m xe
  obtain ⟨e,ea,ee⟩ := ff.2.2 _ xe.1
  have split := charged_split_finite Z hw bare dst pg pf ff mono apart margin wu ee xx dis join
  have ny : BooleanZF.Meet_d pairs B S E Y z := by
    obtain ⟨d,md⟩ := bare.meet _ _ xe.1 hy
    obtain ⟨de,dy⟩ := BooleanZF.meet_bounds_d pairs bare.order md
    have dz := bare.disjoint_l pairs hy md.1 neg dy
      (bare.order.trans _ _ _ md.1 xe.1 neg.1 de (BooleanZF.meet_bounds_d pairs bare.order xe).2)
    exact dz ▸ md
  have ey := apart _ _ _ _ ee yy ny
  refine ⟨ua,?_⟩
  intro d hd
  refine ⟨fun du => ⟨dst.order.trans _ _ _ hd ua xa du (mono _ _ _ _ wu xx wx),
    dst.order.trans _ _ _ hd ua ya du (mono _ _ _ _ wu yy wy)⟩,?_⟩
  rintro ⟨dx,dy⟩
  apply states_test Z hw dst.toBoolean_d hd ua
  intro U st du
  have xu := st.2.1 _ du _ xa dx
  rcases (state_join Z ((boolean_iff Z).mpr dst.toBoolean_d).1 st ua ea split).mp xu with ok | eu
  · exact ok
  exact (st.1.2.1 ((st.2.2.1 _ ea _ ya _ ey).mpr ⟨eu,st.2.1 _ du _ ya dy⟩)).elim

theoremₛ charged_neg_finite (xx : ent X x L) (ny : ent N y L)
    (neg : BooleanZF.Imp_d pairs B S X z N) : BooleanZF.Imp_d pairs A R x o y := by
  have hx := ff.input_mem_of_pairMember xx
  have xa := ff.output_mem_of_pairMember xx
  have ya := ff.output_mem_of_pairMember ny
  obtain ⟨W,top⟩ := bare.imp _ _ bare.bot_mem bare.bot_mem
  have greatestW x (hx : M.mem x B) : ent x W S :=
    (top.2 x hx).mpr (fun _ m => (BooleanZF.meet_bounds_d pairs bare.order m).2)
  obtain ⟨u,ua,wu⟩ := ff.2.2 _ top.1
  have greatest := charged_top Z hw dst pg pf ff margin wu greatestW
  obtain ⟨dis,join⟩ := divide_event Z hw bare top.1 hx neg
    (BooleanZF.meet_comm_d pairs (BooleanZF.meet_of_le_l pairs bare.order hx top.1 (greatestW _ hx)))
    (BooleanZF.meet_comm_d pairs (BooleanZF.meet_of_le_l pairs bare.order neg.1 top.1 (greatestW _ neg.1)))
  have xy := apart _ _ _ _ xx ny dis
  have sum := charged_split_finite Z hw bare dst pg pf ff mono apart margin xx ny wu dis join
  obtain ⟨d,other⟩ := dst.imp _ _ xa dst.bot_mem
  have yd := (other.adjoint_l pairs dst.order ya (BooleanZF.meet_comm_d pairs xy)).mpr
    (dst.order.refl _ dst.bot_mem)
  have dy : ent d y R := by
    apply states_test Z hw dst.toBoolean_d other.1 ya
    intro U st du
    have one := st.2.1 _ du _ ua (greatest d other.1)
    have test := (state_join Z ((boolean_iff Z).mpr dst.toBoolean_d).1 st xa ya sum).mp one
    exact test.resolve_left ((st.2.2.2 _ xa _ other).mp du)
  exact (dst.order.antisymm d y other.1 ya dy yd) ▸ other

theoremₛ charged_boolean_finite : BooleanZF.Bh_d pairs B S z A R o L := by
  obtain ⟨y,ya,zy⟩ := ff.2.2 _ bare.bot_mem
  have zero := (charged_zero Z hw pg pf margin zy ya bare.bot_mem).mpr rfl
  exact ⟨ff,zero ▸ zy,fun _ _ _ _ _ _ => charged_meet_finite Z hw bare dst pg pf ff mono apart margin,
    fun _ _ _ _ => charged_neg_finite Z hw bare dst pg pf ff mono apart margin⟩
end

include hw src dst pg pf ff mono apart margin

theoremₛ charged_meet (xx : ent X x L) (yy : ent Y y L) (wu : ent W u L)
    (m : BooleanZF.Meet_d pairs B S X Y W) : BooleanZF.Meet_d pairs A R x y u :=
  charged_meet_finite Z hw src.toBoolean_d dst pg pf ff mono apart margin xx yy wu m

theoremₛ charged_neg (xx : ent X x L) (ny : ent N y L)
    (neg : BooleanZF.Imp_d pairs B S X z N) : BooleanZF.Imp_d pairs A R x o y :=
  charged_neg_finite Z hw src.toBoolean_d dst pg pf ff mono apart margin xx ny neg

theoremₛ charged_boolean : BooleanZF.Bh_d pairs B S z A R o L :=
  charged_boolean_finite Z hw src.toBoolean_d dst pg pf ff mono apart margin

end InfinitaryCombinatorics.Formalizations.UniversalNull.RandomInput

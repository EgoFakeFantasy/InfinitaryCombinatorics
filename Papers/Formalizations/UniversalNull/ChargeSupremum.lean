import Formalizations.UniversalNull.ChargeBoolean
import Formalizations.UniversalNull.ExhaustiveMarginal

/-! A charge-preserving Boolean map out of an exhaustive algebra is
complete. Take the ideal below a putative upper bound. Exhaustion of
this ideal leaves no room for a positive part of the missing supremum. -/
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
    (dst : BooleanZF.Cba_d pairs A R o)
    (pg : Probability_d pairs w B S z g) (pf : Probability_d pairs w A R o f)
    (ff : fn L B A)
    (mono : ∀ X Y x y, ent X x L → ent Y y L → ent X Y S → ent x y R)
    (apart : ∀ X Y x y, ent X x L → ent Y y L → BooleanZF.Meet_d pairs B S X Y z →
      BooleanZF.Meet_d pairs A R x y o)
    (margin : ∀ X x r s, ent X x L → ent X r g → ent x s f → ValueEq_d M r s)

include Z src in
theoremₛ sup_refinement (sub : M.MemberSubset I B) (sup : BooleanZF.Bsup_d pairs B S I W)
    (hp : M.mem P B) (pos : P ≠ z) (pw : ent P W S) :
    ∃ X, M.mem X B ∧ X ≠ z ∧ ent X P S ∧ ∃ Y, M.mem Y I ∧ ent X Y S := by
  obtain ⟨N,neg⟩ := src.imp _ _ hp src.bot_mem
  by_contra miss
  have wn := sup.2.2 N neg.1 (by
    intro Y yi
    obtain ⟨X,m⟩ := src.meet _ _ (sub _ yi) hp
    obtain ⟨xy,xp⟩ := BooleanZF.meet_bounds_d pairs src.order m
    have zero : X = z := Classical.byContradiction fun nz => miss ⟨X,m.1,nz,xp,Y,yi,xy⟩
    exact (neg.adjoint_l pairs src.order (sub _ yi) m).mpr (zero ▸ src.order.refl z src.bot_mem))
  exact pos (src.toBoolean_d.disjoint_l pairs hp hp neg (src.order.refl _ hp)
    (src.order.trans _ _ _ hp sup.1 neg.1 pw wn))

include hw dst in
theoremₛ remove_left (hx : M.mem x A) (hy : M.mem y A) (hc : M.mem c A)
    (split : BooleanZF.Join_d pairs A R x y u) (cu : ent c u R)
    (miss : ∀ U, State_d pairs A R o U → M.mem c U → ¬ M.mem x U) : ent c y R := by
  apply states_test Z hw dst.toBoolean_d hc hy
  intro U st ch
  exact ((state_join Z ((boolean_iff Z).mpr dst.toBoolean_d).1 st hx hy split).mp
    (st.2.1 _ ch _ split.1 cu)).resolve_left (miss U st ch)

include hw src dst pg pf ff mono apart margin in
theoremₛ charged_complete (exh : Exhaustive_d pairs w B S z g) :
    BooleanZF.Cbh_d pairs B S z A R o L := by
  have hom := charged_boolean Z hw src dst pg pf ff mono apart margin
  refine ⟨hom,?_⟩
  intro I W u sub sup wu
  refine ⟨fun X x xi xx => mono _ _ _ _ xx wu (sup.2.1 _ xi),?_⟩
  intro d hd upper
  have hu := ff.output_mem_of_pairMember wu
  by_cases eq : W = z
  · have zero := ff.1.2 _ _ _ wu (eq ▸ hom.zero)
    exact zero ▸ dst.bot_le d hd
  obtainₛ E,cut := ⟪X ∈ B | entry_sat_l(X,W,S) ∧ ∃ x, entry_sat_l(X,x,L) ∧ entry_sat_l(x,d,R)⟫
  have dense P (hp : M.mem P B) (nz : P ≠ z) (pw : ent P W S) :
      ∃ X, M.mem X E ∧ X ≠ z ∧ ent X P S := by
    obtain ⟨X,hx,xn,xp,Y,yi,xy⟩ := sup_refinement Z src sub sup hp nz pw
    obtain ⟨x,xa,xx⟩ := ff.2.2 _ hx
    obtain ⟨y,ya,yy⟩ := ff.2.2 _ (sub _ yi)
    exact ⟨X,(cut _).mpr ⟨hx,src.order.trans _ _ _ hx hp sup.1 xp pw,x,xx,
      dst.order.trans _ _ _ xa ya hd (mono _ _ _ _ xx yy xy) (upper _ _ yi yy)⟩,xn,xp⟩
  have closed X (xe : M.mem X E) Y (ye : M.mem Y E) (xy : BooleanZF.Meet_d pairs B S X Y z)
      T (j : BooleanZF.Join_d pairs B S X Y T) : M.mem T E := by
    obtain ⟨_,xw,x,xx,xd⟩ := (cut _).mp xe
    obtain ⟨_,yw,y,yy,yd⟩ := (cut _).mp ye
    obtain ⟨t,_,tt⟩ := ff.2.2 _ j.1
    have add := charged_split Z hw src dst pg pf ff mono apart margin xx yy tt xy j
    exact (cut _).mpr ⟨j.1,(j.2 _ sup.1).mpr ⟨xw,yw⟩,t,tt,(add.2 _ hd).mpr ⟨xd,yd⟩⟩
  obtain ⟨a,neg⟩ := dst.imp _ _ hd dst.bot_mem
  obtain ⟨c,m⟩ := dst.meet _ _ hu neg.1
  apply (dst.toBoolean_d.neg_test_l pairs hu hd neg m).mpr
  obtain ⟨_,_,fg⟩ := pf.1
  obtain ⟨_,_,gg⟩ := pg.1
  obtain ⟨r,_,cr⟩ := fg.2.2 _ m.1
  apply charge_zero Z hw pf cr (1+1)
  intro n
  obtain ⟨X,xe,Y,yb,dis,add,tiny⟩ := exh W sup.1 eq E
    (fun _ h => ((cut _).mp h).1) (fun _ h => ((cut _).mp h).2.1) dense closed _ n.mem
  obtain ⟨_,_,x,xx,xd⟩ := (cut _).mp xe
  obtain ⟨y,ya,yy⟩ := ff.2.2 _ yb
  have j := charged_split Z hw src dst pg pf ff mono apart margin xx yy wu dis add
  obtain ⟨cu,ca⟩ := BooleanZF.meet_bounds_d pairs dst.order m
  have cy := remove_left Z hw dst (ff.output_mem_of_pairMember xx) ya m.1 j cu (by
    intro U st ch xh
    exact (st.2.2.2 _ hd _ neg).mp (st.2.1 _ ch _ neg.1 ca) (st.2.1 _ xh _ hd xd))
  obtain ⟨s,_,ys⟩ := fg.2.2 _ ya
  obtain ⟨t,_,yt⟩ := gg.2.2 _ yb
  have hr := (pf.2.1 _ _ cr).1
  have hs := (pf.2.1 _ _ ys).1
  have ht := (pg.2.1 _ _ yt).1
  have le := (value_le hr hs).mp (charge_le Z hw dst pf cr ys cy) n
  have bd := (value_le hs ht).mp (margin _ _ _ _ yy yt ys).2 n
  have zero : digit ht n = 0 := Pricing.mesh_zero Z (tiny _ _ yt (digit_entry ht n))
  rw [zero,zero_add] at bd
  exact le_trans le (add_le_add_left bd _)

end InfinitaryCombinatorics.Formalizations.UniversalNull.RandomInput

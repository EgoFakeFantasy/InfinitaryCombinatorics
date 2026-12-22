import Formalizations.UniversalNull.DiagonalSmall
import Formalizations.UniversalNull.KeyGroup

/-! The pullback is an automorphism of the actual order of positive
measurable representatives. No quotient by null sets is required. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.RandomInput
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport
open InfinitaryCombinatorics.CountableSupport.CantorMass
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "ent" => Entry_d M
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)
variable {w P X T R b D V k l m n i j p q r f g h x y a c d s t : M.Domain}

variable {A B C E F G H I J K L S U W Y v u z : M.Domain}
local_alias "plus" => M.IsOrdinalAddition pairs
local_alias "pow" => M.IsPowerSetOf
local_alias "card" => M.CardinalLessOrEqual pairs

open InfinitaryCombinatorics.Formalizations.UniversalNull.Forest
variable {N O e o : M.Domain}

open InfinitaryCombinatorics.Formalizations.UniversalNull.Insertion
open Guardrail.Prediction
open YesMetaZFC.SetTheory.Internal

variable {Q f' g' : M.Domain}

variable (M : Structure.{u}) in
set_predicate Pullback_d / pullback_m (P D f H) in M :=
  ⟪∀ X Y, entry_sat_l(X,Y,H) ↔ X ∈ D ∧ Y ∈ D ∧ pre_sat_l(P,f,X,Y)⟫

theoremₛ pre_positive (random : Full_d pairs w P D V) (a : Twin_d pairs w P f g)
    (sf : SmallPre_d pairs w P f) (sg : SmallPre_d pairs w P g)
    (hx : M.mem X D) (pre : Pre_d M P f X Y) : M.mem Y D := by
  obtain ⟨mx,nx⟩ := (random.1 X).mp hx
  exact (random.1 Y).mpr ⟨pre_meas Z a sf mx pre,fun ny =>
    nx (pre_null Z (swap_twin Z a) sg ny (twin_pre Z a mx.1 pre))⟩

theoremₛ pre_incl (a : Twin_d pairs w P f g) (sx : M.MemberSubset X P)
    (xy : Pre_d M P f X Y) (uv : Pre_d M P f U V) : M.MemberSubset X U ↔ M.MemberSubset Y V := by
  constructor
  · intro sub x hx
    obtain_dep ⟨hp,y,hy,e⟩ := (xy x).mp hx
    exact (uv x).mpr ⟨hp,y,sub y hy,e⟩
  intro sub x hx
  obtain_dep ⟨y,_,e⟩ := a.2.1.2.2 x (sx x hx)
  have yx := (a.2.2.1 y x).mpr e
  exact (read_pre Z a.1 uv yx).mp (sub y ((read_pre Z a.1 xy yx).mpr hx))

theoremₛ spatial (random : Full_d pairs w P D V) (a : Twin_d pairs w P f g)
    (sf : SmallPre_d pairs w P f) (sg : SmallPre_d pairs w P g) :
    ∃ H, Aut_d M D V D H ∧ Pullback_d M P D f H := by
  obtainₛ H,fn,read := ⟪X ∈ D ↦ Y ∈ D | Y ∈ D ∧ pre_sat_l(P,f,X,Y)⟫ using pairs
  case total =>
    intro X hx
    obtain_dep ⟨Y,xy⟩ := pre_exists Z P f X
    exact ⟨Y,pre_positive Z random a sf sg hx xy,xy⟩
  case unique =>
    exact fun _ _ Y U p q => Z.1.eq_of_same_members Y U fun x => (p.2 x).trans (q.2 x).symm
  have sub X (hx : M.mem X D) := ((random.1 X).mp hx).1.1
  have bij : M.IsSetBijectionFromTo pairs H D D := by
    refine ⟨⟨fn,?_⟩,?_⟩
    · intro X U Y p q
      obtain ⟨hx,_,xy⟩ := (read X Y).mp p
      obtain ⟨hu,_,uy⟩ := (read U Y).mp q
      exact Z.1.eq_of_same_members X U fun x =>
        (twin_pre Z a (sub X hx) xy x).trans (twin_pre Z a (sub U hu) uy x).symm
    intro Y hy
    obtain_dep ⟨X,yx⟩ := pre_exists Z P g Y
    have hx := pre_positive Z random (swap_twin Z a) sg sf hy yx
    exact ⟨X,hx,(read X Y).mpr ⟨hx,hy,twin_pre Z (swap_twin Z a) (sub Y hy) yx⟩⟩
  refine ⟨H,aut_of_bij_l Z.1 (KP.exists_pair kp) bij ?_ ?_,read⟩
  · intro X U Y W p q
    obtain ⟨hx,hy,xy⟩ := (read X Y).mp p
    obtain ⟨hu,hh,uw⟩ := (read U W).mp q
    have ord := random.2.1.2.2.2.1
    exact (ord X hx U hu).trans ((pre_incl Z a (sub X hx) xy uw).trans (ord Y hy W hh).symm)
  intro X Y p
  exact ⟨fun e => (KP.mem_irrefl_d kp D (e ▸ fn.input_mem_of_pairMember p)).elim,
    fun e => (KP.mem_irrefl_d kp D (e ▸ fn.output_mem_of_pairMember p)).elim⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.RandomInput

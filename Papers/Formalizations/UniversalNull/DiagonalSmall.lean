import Formalizations.UniversalNull.DiagonalHomeo

/-! A clopen modulus of absolute continuity controls arbitrary open
errors. This is used on the full algebra, including completed sets. -/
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

variable (K₀ : kpair_convention_l.Interpretation M) in
set_predicate SmallPre_d / smallPre_m (w P f) in M using K₀ :=
  ⟪∀ i ∈ w, ∃ j ∈ w, ∀ X Y, CantorMass.clopen_sat_l(w,P,X) → pre_sat_l(P,f,X,Y) →
    CantorMass.tiny_sat_l(w,j,X) → CantorMass.tiny_sat_l(w,i,Y)⟫

theoremₛ pre_error (a : Twin_d pairs w P f g) (small : SmallPre_d pairs w P f)
    (hi : M.mem i w) : ∃ j, M.mem j w ∧ ∀ U Y, Error_d pairs w P j U →
    Pre_d M P f U Y → Error_d pairs w P i Y := by
  obtain_dep ⟨j,hj,law⟩ := small i hi
  refine ⟨j,hj,?_⟩
  intro U Y err pre
  refine ⟨pre_open Z a.1 a.2.2.2.1 err.1 pre,?_⟩
  intro C cl sub
  obtain_dep ⟨A,ca⟩ := pre_exists Z P g C
  have op := pre_clopen Z a.2.1 a.2.2.2.2 cl ca
  refine law A C op (twin_pre Z (swap_twin Z a) cl.1 ca) (err.2 A op ?_)
  intro x hx
  obtain_dep ⟨_,y,hy,xy⟩ := (ca x).mp hx
  exact (read_pre Z a.1 pre ((a.2.2.1 y x).mpr xy)).mp (sub y hy)

theoremₛ pre_null (a : Twin_d pairs w P f g) (small : SmallPre_d pairs w P f)
    (nu : Null_d pairs w P X) (pre : Pre_d M P f X Y) : Null_d pairs w P Y := by
  refine ⟨fun _ h => ((pre _).mp h).1,?_⟩
  intro i hi
  obtain_dep ⟨j,hj,law⟩ := pre_error Z a small hi
  obtain_dep ⟨U,op,lt,sub⟩ := nu.2 j hj
  obtain_dep ⟨A,ua⟩ := pre_exists Z P f U
  obtain ⟨oa,la⟩ := law U A ⟨op,lt⟩ ua
  refine ⟨A,oa,la,?_⟩
  intro x hx
  obtain_dep ⟨hp,y,hy,xy⟩ := (pre x).mp hx
  exact (ua x).mpr ⟨hp,y,sub y hy,xy⟩

theoremₛ pre_meas (a : Twin_d pairs w P f g) (small : SmallPre_d pairs w P f)
    (mx : Meas_d pairs w P X) (pre : Pre_d M P f X Y) : Meas_d pairs w P Y := by
  refine ⟨fun _ h => ((pre _).mp h).1,?_⟩
  intro i hi
  obtain_dep ⟨j,hj,law⟩ := pre_error Z a small hi
  obtain_dep ⟨U,C,err,cl,out⟩ := mx.2 j hj
  obtain_dep ⟨A,ua⟩ := pre_exists Z P f U
  obtain_dep ⟨B,cb⟩ := pre_exists Z P f C
  refine ⟨A,B,law U A err ua,pre_clopen Z a.1 a.2.2.2.1 cl cb,?_⟩
  intro x nx
  by_cases hp : M.mem x P
  · obtain_dep ⟨y,_,xy⟩ := a.1.2.2 x hp
    exact (read_pre Z a.1 pre xy).trans ((out y (fun h => nx ((read_pre Z a.1 ua xy).mpr h))).trans
      (read_pre Z a.1 cb xy).symm)
  exact ⟨fun h => (hp ((pre x).mp h).1).elim,fun h => (hp ((cb x).mp h).1).elim⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.RandomInput

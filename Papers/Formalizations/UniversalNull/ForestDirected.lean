import Formalizations.UniversalNull.ForestRow
import Formalizations.UniversalNull.Birth

/-! Realize slotwise directed choices simultaneously, including the
empty format. The choices need not come from generic filters. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.Forest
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

variable {I U J F G H K A S z B E Y W L Q : M.Domain}

section
variable (M : Structure.{u})
set_predicate Choices_d / choices_m (I T R F) in M :=
  ⟪∀ i ∈ I, ∃ H, entry_sat_l(i,H,F) ∧ Birth.base_sat_l(T,R,T,H) ∧
    ∀ K, entry_sat_l(i,K,F) → Formula.satisfies_extensionalEq_iff_eq(H,K)⟫

set_predicate Fits_d / fits_m (F i a) in M :=
  ⟪∃ H, entry_sat_l(i,H,F) ∧ a ∈ H⟫

set_predicate Accepted_d / accepted_m (I F f) in M :=
  ⟪∀ i ∈ I, ∀ a, entry_sat_l(i,a,f) → Fits_d(F,i,a)⟫

set_predicate BelowBoth_d / belowBoth_m (R F f g i d) in M :=
  ⟪Fits_d(F,i,d) ∧ ∀ a c, entry_sat_l(i,a,f) → entry_sat_l(i,c,g) →
    entry_sat_l(d,a,R) ∧ entry_sat_l(d,c,R)⟫
end

theoremₛ choose_row (choices : Choices_d M I T R F) :
    ∃ f, M.IsSetFunctionFromTo pairs f I T ∧ Accepted_d M I F f := by
  let ρ := (Definable.nilEnv F).push F
  let φ : BinarySchema 1 := { code := closedₛ fits_m (.bound 2) (.bound 1) .newest }
  have rel i a : φ.denote ρ i a ↔ Fits_d M F i a := readₛ fits_sat_l M Z.1 ..
  obtain_dep ⟨f,fn,law⟩ := ZFC.uniformize_formula_l pairs Z φ ρ (X := I) (Y := T) (by
    intro i hi
    obtain_dep ⟨H,ih,base,_⟩ := choices i hi
    obtain_dep ⟨a,ha⟩ := base.2.2.1
    exact ⟨a,base.1 a ha,(rel i a).mpr ⟨H,ih,ha⟩⟩)
  exact ⟨f,fn,fun i _ a ia => (rel i a).mp (law i a ia)⟩

theoremₛ merge_row (choices : Choices_d M I T R F)
    (ff : M.IsSetFunctionFromTo pairs f I T) (fg : M.IsSetFunctionFromTo pairs g I T)
    (af : Accepted_d M I F f) (ag : Accepted_d M I F g) :
    ∃ h, M.IsSetFunctionFromTo pairs h I T ∧ Accepted_d M I F h ∧
      RowLe_d M I R h f ∧ RowLe_d M I R h g := by
  let ρ := ((((Definable.nilEnv R).push R).push F).push f).push g
  let φ : BinarySchema 4 := {
    code := closedₛ belowBoth_m (.bound 5) (.bound 4)
      (.bound 3) (.bound 2) (.bound 1) .newest }
  have rel i d : φ.denote ρ i d ↔ BelowBoth_d M R F f g i d := readₛ belowBoth_sat_l M Z.1 ..
  obtain_dep ⟨h,fn,law⟩ := ZFC.uniformize_formula_l pairs Z φ ρ (X := I) (Y := T) (by
    intro i hi
    obtain_dep ⟨H,ih,base,uniq⟩ := choices i hi
    obtain_dep ⟨a,_,ia⟩ := ff.2.2 i hi
    obtain_dep ⟨c,_,ic⟩ := fg.2.2 i hi
    obtain_dep ⟨Y,iy,ay⟩ := af i hi a ia
    obtain_dep ⟨K,ik,ck⟩ := ag i hi c ic
    obtain_dep ⟨d,hd,da,dc⟩ := base.2.2.2 a ((uniq Y iy).symm ▸ ay) c ((uniq K ik).symm ▸ ck)
    refine ⟨d,base.1 d hd,(rel i d).mpr ⟨⟨H,ih,hd⟩,?_⟩⟩
    intro u v iu iv
    exact ⟨(ff.1.2 i a u ia iu) ▸ da,(fg.1.2 i c v ic iv) ▸ dc⟩)
  have get i d id' := (rel i d).mp (law i d id')
  refine ⟨h,fn,fun i _ d id' => (get i d id').1,?_,?_⟩
  · intro i hi d a id' ia
    obtain_dep ⟨c,_,ic⟩ := fg.2.2 i hi
    exact ((get i d id').2 a c ia ic).1
  intro i hi d c id' ic
  obtain_dep ⟨a,_,ia⟩ := ff.2.2 i hi
  exact ((get i d id').2 a c ia ic).2

variable (K₀ : kpair_convention_l.Interpretation M) in
set_predicate AcceptedCondition_d / acceptedCondition_m (w P T b n I F p) in M using K₀ :=
  ⟪level_sat_l(w,P,b,p,n) ∧ ∃ f, Formula.satisfies_isFunctionFromTo_iff(f,I,T) ∧
    records_sat_l(I,p,f) ∧ accepted_sat_l(I,F,f)⟫

variable (hw : M.IsOmega w) (py : M.IsPowerSetOf P w) (hn : M.mem n w)
    (pn : M.IsPowerSetOf U n) (slots : M.IsCartesianProduct pairs I n U)
    (sys : System_d pairs w P X T R b D V)
include hw py hn pn slots sys

theoremₛ accepted_base (labels : Cond_order_d M T R T) (hb : M.mem b T)
    (choices : Choices_d M I T R F) :
    ∃ E, Birth.Base_d M D V D E ∧ ∀ p, M.mem p E ↔ M.mem p D ∧
      AcceptedCondition_d pairs w P T b n I F p := by
  obtainₛ E,cut := ⟪p ∈ D | acceptedCondition_sat_l(w,P,T,b,n,I,F,p)⟫ using pairs
  refine ⟨E,⟨fun p h => ((cut p).mp h).1,fun h => KP.mem_irrefl_d kp D ((cut D).mp h).1,?_,?_⟩,cut⟩
  · obtain_dep ⟨f,ff,af⟩ := choose_row Z choices
    obtain_dep ⟨p,hp,lp,rp⟩ := install Z hw py hn pn slots sys hb ff
    exact ⟨p,(cut p).mpr ⟨hp,lp,f,ff,rp,af⟩⟩
  intro p pe q qe
  obtain_dep ⟨hp,lp,f,ff,rp,af⟩ := (cut p).mp pe
  obtain_dep ⟨hq,lq,g,fg,rq,ag⟩ := (cut q).mp qe
  obtain_dep ⟨h,fh,ah,hf,hg⟩ := merge_row Z choices ff fg af ag
  obtain_dep ⟨r,hr,lr,rr⟩ := install Z hw py hn pn slots sys hb fh
  exact ⟨r,(cut r).mpr ⟨hr,lr,h,fh,rr,ah⟩,
    (row_order Z hw py hn pn slots sys labels hb hr lr fh rr hp lp ff rp).mpr hf,
    (row_order Z hw py hn pn slots sys labels hb hr lr fh rr hq lq fg rq).mpr hg⟩


end InfinitaryCombinatorics.Formalizations.UniversalNull.Forest

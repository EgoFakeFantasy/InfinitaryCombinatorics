import Formalizations.UniversalNull.ForestLevelState

/-! Bound antichains format by format. A voter accepting two rows
gives a common condition by simultanously merging their labels.
The bound on a level need not be uniform over levels. -/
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

open InfinitaryCombinatorics.Formalizations.UniversalNull.Samples
variable {N O C Z' E' J' I' L' Q' Y' v u : M.Domain}

theoremₛ level_count (hw : M.IsOmega w) (py : M.IsPowerSetOf P w) (hn : M.mem n w)
    (sys : System_d pairs w P X T R b D V) (labels : Cond_order_d M T R T) (hb : M.mem b T)
    (lab : LabelTrials_d pairs w T R J H L G)
    (anti : Antichain_d M D V D E) (level : ∀ p, M.mem p E → Level_d M w P b p n) :
    M.CardinalLessOrEqual pairs E w := by
  obtainₛ U,pn := ⟪𝒫(n)⟫
  obtainₛ I,slots := ⟪n × U⟫ using pairs
  have fin := ZF.finite_product_l pairs zf hw ⟨n,hn,CantorMass.refl Z n⟩ (small_words Z hw hn pn) slots
  obtainₛ C,space := ⟪I ⟶ T⟫ using pairs
  obtain_dep ⟨N,Q,O,F,trials,draw,freq⟩ := row_trials Z hw hb space fin lab
  obtainₛ B,pow := ⟪𝒫(E)⟫
  obtainₛ A,fn,graph := ⟪j ∈ N ↦ Y ∈ B | ∀ p, p ∈ Y ↔ p ∈ E ∧
    ∃ f ∈ C, records_sat_l(I,p,f) ∧ vote_sat_l(F,f,j)⟫ using pairs
  case total =>
    intro j _
    obtainₛ Y,cut := ⟪p ∈ E | ∃ f ∈ C, records_sat_l(I,p,f) ∧ vote_sat_l(F,f,j)⟫
    exact ⟨Y,cut⟩
  case unique => exact fun _ _ U V a b => Z.1.eq_of_same_members U V fun f => (a f).trans (b f).symm
  case bound => exact fun _ Y _ h => (pow Y).mpr (fun p hp => ((h p).mp hp).1)
  apply count_votes Z hw trials (F := A)
  · intro p hp
    obtain_dep ⟨f,ff,rec'⟩ := record Z hw py hn pn slots sys (anti.1 p hp).1
    have hf := (space f).mpr ff
    obtain_dep ⟨m,hm,fr⟩ := freq f hf
    refine ⟨m,hm,frequency_mono Z trials ?_ fr⟩
    intro j hj vote
    obtain_dep ⟨Y,_,jy⟩ := fn.2.2 j hj
    exact ⟨Y,jy,(((graph j Y).mp jy).2 p).mpr ⟨hp,f,hf,rec',vote⟩⟩
  intro p hp q hq j hj vp vq
  obtain_dep ⟨W,choices,votes⟩ := draw j hj
  obtain_dep ⟨K,base,cut⟩ := accepted_base Z hw py hn pn slots sys labels hb choices
  have accepts d (hd : M.mem d E) (vote : Vote_d M A d j) : M.mem d K := by
    obtain_dep ⟨Y,jy,dy⟩ := vote
    obtain_dep ⟨_,f,hf,rec',yes⟩ := (((graph j Y).mp jy).2 d).mp dy
    exact (cut d).mpr ⟨(anti.1 d hd).1,level d hd,f,(space f).mp hf,rec',(votes f hf).mp yes⟩
  obtain_dep ⟨r,hr,rp,rq⟩ := base.2.2.2 p (accepts p hp vp) q (accepts q hq vq)
  exact anti.2 p q hp hq ⟨r,⟨base.1 r hr,Insertion.proper Z (base.1 r hr),rp⟩,rq⟩

theoremₛ forest_ccc (hw : M.IsOmega w) (py : M.IsPowerSetOf P w)
    (sys : System_d pairs w P X T R b D V) (labels : Cond_order_d M T R T) (hb : M.mem b T)
    (lab : LabelTrials_d pairs w T R J H L G) : Ccc_d M pairs w D V D := by
  intro E anti
  let η := (((Definable.nilEnv w).push w).push P).push b
  let φ : BinarySchema 3 := {
    code := closedₛ level_m (.bound 4) (.bound 3) (.bound 2) .newest (.bound 1) }
  have read n p : φ.denote η n p ↔ Level_d M w P b p n :=
    readₛ level_sat_l M Z.1 ((η.push n).push p) (.bound 4) (.bound 3) (.bound 2) .newest (.bound 1)
  refine ZFC.countable_cover_l pairs Z hw φ η (CantorMass.refl Z w) ?_ ?_
  · intro n hn Y cut
    have sub p h := ((cut p).mp h).1
    exact level_count Z hw py hn sys labels hb lab
      ⟨fun p h => anti.1 p (sub p h),fun p q a c => anti.2 p q (sub p a) (sub q c)⟩
      (fun p h => (read n p).mp ((cut p).mp h).2)
  intro p hp
  obtain_dep ⟨_,n,hn,lp⟩ := (sys.2.1 p).mp (anti.1 p hp).1
  exact ⟨n,hn,(read n p).mpr lp⟩


end InfinitaryCombinatorics.Formalizations.UniversalNull.Forest

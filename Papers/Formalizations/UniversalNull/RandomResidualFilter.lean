import Formalizations.UniversalNull.RandomResidualRate

/-! One proper filter for every measurable test. The directed parameters
are finite families of tests and lower bounds on the precision. -/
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

open InfinitaryCombinatorics.Formalizations.UniversalNull.Samples
variable {Q M' E' I' J' L' U' V' W' Y' : M.Domain}

variable (K₀ : kpair_convention_l.Interpretation M) in
set_predicate CellTail_d / cellTail_m (w P D I W) in M using K₀ :=
  ⟪∃ T, T ⊆ D ∧ finite_sat_l(w,T) ∧ ∃ k ∈ w,
    ∀ Q ∈ I, ∀ U, CantorMass.error_sat_l(w,P,k,U) → ∀ n ∈ w,
    uniformCells_sat_l(P,T,U,n) → residualCells_sat_l(w,P,D,U,n,Q) → Q ∈ W⟫

theoremₛ cell_filter (hw : M.IsOmega w) (random : Full_d pairs w P D V) :
    ∃ I L, Trials_d pairs w D I L ∧ ∀ W, M.mem W L ↔ M.MemberSubset W I ∧ CellTail_d pairs w P D I W := by
  have py := random.2.1.1
  obtainₛ I,space := ⟪Q ∈ 𝒫(D) | finite_sat_l(w,Q) ∧ ∃ Y, Y ∈ Q⟫ using pairs
  obtainₛ L,cut := ⟪W ∈ 𝒫(I) | cellTail_sat_l(w,P,D,I,W)⟫ using pairs
  refine ⟨I,L,⟨fun Q h => (space Q).mp h,⟨fun W h => ((cut W).mp h).1,?_,?_,?_⟩,?_⟩,cut⟩
  · obtain_dep ⟨e,empty,he⟩ := hw.1.1
    exact (cut I).mpr ⟨fun _ h => h,e,fun x h => (empty x h).elim,
      ZF.finite_empty_l pairs zf hw empty,e,he,fun _ h _ _ _ _ _ _ => h⟩
  · intro A B al ab bi
    obtain_dep ⟨_,T,sub,fin,k,hk,tail⟩ := (cut A).mp al
    exact (cut B).mpr ⟨bi,T,sub,fin,k,hk,fun Q h U e n a b c => ab Q (tail Q h U e n a b c)⟩
  · intro A B al bl
    obtain_dep ⟨ai,T,sub,fin,i,hi,left⟩ := (cut A).mp al
    obtain_dep ⟨_,E,sub',fin',j,hj,right⟩ := (cut B).mp bl
    obtain_dep ⟨k,hk,ik,jk⟩ := join_nat Z hw hi hj
    obtainₛ H,un := ⟪T ∪ E⟫
    obtainₛ W,meet := ⟪Q ∈ A | Q ∈ B⟫
    refine ⟨W,(cut W).mpr ⟨fun Q h => ai Q ((meet Q).mp h).1,H,
      fun X h => ((un X).mp h).elim (sub X) (sub' X),
      ZF.finite_union_l pairs zf hw fin fin' un,k,hk,?_⟩,
      fun Q h => ((meet Q).mp h).1,fun Q h => ((meet Q).mp h).2⟩
    intro Q h U err n hn dec cell
    exact (meet Q).mpr ⟨left Q h U (error_weaken Z err ik) n hn
      (fun x a => dec x ((un x).mpr (.inl a))) cell,right Q h U (error_weaken Z err jk) n hn
      (fun x a => dec x ((un x).mpr (.inr a))) cell⟩
  intro W wl
  obtain_dep ⟨_,T,sub,fin,k,hk,tail⟩ := (cut W).mp wl
  have ex : ∃ i, M.mem i w ∧ ¬ Bound_d pairs w P i P := by
    apply Classical.byContradiction
    intro h
    exact CantorMass.proper Z hw py ((null_iff_bound Z hw py (X := P) (fun _ a => a)).mpr
      (fun i hi => Classical.byContradiction (fun b => h ⟨i,hi,b⟩)))
  obtain_dep ⟨i,hi,large⟩ := ex
  obtain_dep ⟨j,hj,ik,kj⟩ := join_nat Z hw hi hk
  obtain_dep ⟨U,err,n,hn,dec⟩ := uniform_cells Z hw py fin
    (fun X h => ((random.1 X).mp (sub X h)).1) j hj
  obtain_dep ⟨Q,cell⟩ := residual_cells Z hw random hn err.1
  obtainₛ B,pn := ⟪𝒫(n)⟫
  obtain_dep ⟨m,hm,bm⟩ := small_words Z hw hn pn
  refine ⟨Q,tail Q ((space Q).mpr ⟨cell.1,⟨m,hm,trans Z (cell.2.1 B pn) bm⟩,?_⟩)
    U (error_weaken Z err kj) n hn dec cell⟩
  apply Classical.byContradiction
  intro none
  obtain_dep ⟨N,nu,cover⟩ := cell.2.2
  apply large
  intro l hl
  obtain_dep ⟨A,op,lt,na⟩ := nu.2 l hl
  refine ⟨A,U,⟨op,lt⟩,error_weaken Z err ik,?_⟩
  intro x hx xa
  apply Classical.byContradiction
  intro xu
  obtain_dep ⟨Y,hq,_⟩ := cover x hx xu (fun h => xa (na x h))
  exact none ⟨Y,hq⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.RandomInput

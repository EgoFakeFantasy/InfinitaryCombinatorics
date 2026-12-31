import Formalizations.UniversalNull.RandomResidualCells
import Formalizations.UniversalNull.RandomUniformCells

/-! Counting the retained cells. If X has no bound at precision i, then
at precision j > i the cells inside X occupy at least 1/|P(j)| of the trial. -/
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

theoremₛ residue_rate (hw : M.IsOmega w) (random : Full_d pairs w P D V)
    (hn : M.mem n w) (hj : M.mem j w) (ij : M.mem i j) (err : Error_d pairs w P j U)
    (unif : UniformCells_d M P T U n) (cells : ResidualCells_d pairs w P D U n Q)
    (hx : M.mem X T) (sub : M.MemberSubset X P) (big : ¬ Bound_d pairs w P i X)
    (pj : pow J j) (keep : ∀ Y, M.mem Y Q → M.MemberSubset Y X → M.mem Y H) :
    Lower_d pairs J H Q := by
  have py := random.2.1.1
  obtain_dep ⟨N,nu,cover⟩ := cells.2.2
  obtainₛ C,cut := ⟪x ∈ P | ∃ Y ∈ Q, residue_sat_l(P,U,n,x,Y) ∧ Y ⊆ X⟫
  have dec : Decided_d M P C n := by
    intro x h y hy eq
    obtain_dep ⟨_,Y,hq,res,yx⟩ := (cut x).mp h
    exact (cut y).mpr ⟨hy,Y,hq,fun z => (res z).trans (and_congr_right fun _ =>
      and_congr_right fun _ => ⟨link (CantorMass.flip eq),link eq⟩),yx⟩
  have large : ¬ Cost_d pairs w J C := by
    intro small
    have cl : Clopen_d M w P C := ⟨fun x h => ((cut x).mp h).1,n,hn,dec⟩
    obtain_dep ⟨B,eb,un⟩ := error_add Z hw py hj ij err
      (show Error_d pairs w P j C from ⟨open_of_clopen cl,light Z P ⟨J,pj,small⟩⟩)
    apply big
    intro l hl
    obtain_dep ⟨A,op,lt,na⟩ := nu.2 l hl
    refine ⟨A,B,⟨op,lt⟩,eb,?_⟩
    intro x xx xa
    apply (un x).mpr
    by_cases xu : M.mem x U
    · exact .inl xu
    have xp := sub x xx
    obtain_dep ⟨Y,hq,res⟩ := cover x xp xu (fun h => xa (na x h))
    refine .inr ((cut x).mpr ⟨xp,Y,hq,res,?_⟩)
    intro y hy
    obtain ⟨yp,yu,eq⟩ := (res y).mp hy
    exact unif X hx x xx xu y yp yu eq
  obtainₛ W,pw := ⟪𝒫(n)⟫
  obtain_dep ⟨A,wa⟩ := words Z n C
  obtain_dep ⟨E,ja,le⟩ := large_words Z hw py hn dec pw wa large
  have ah : card A H := by
    obtainₛ f,fn,law := ⟪x ∈ A ↦ Y ∈ H | residue_sat_l(P,U,n,x,Y)⟫ using pairs
    case total =>
      intro x ha
      obtain_dep ⟨_,Y,_,res,_⟩ := (cut x).mp ((wa x).mp ha).1
      exact ⟨Y,res⟩
    case unique => exact fun _ _ Y B a b => Z.1.eq_of_same_members Y B fun x => (a x).trans (b x).symm
    case bound =>
      intro x Y ha res
      obtain_dep ⟨_,B,hb,r,s⟩ := (cut x).mp ((wa x).mp ha).1
      exact (Z.1.eq_of_same_members B Y fun a => (r a).trans (res a).symm) ▸ keep B hb s
    refine ⟨f,fn,?_⟩
    intro x y Y ex ey
    obtain ⟨xa,rx⟩ := (law x Y).mp ex
    obtain ⟨ya,ry⟩ := (law y Y).mp ey
    obtain_dep ⟨_,B,hb,r,_⟩ := (cut x).mp ((wa x).mp xa).1
    have yq : M.mem Y Q := (Z.1.eq_of_same_members B Y fun a => (r a).trans (rx a).symm) ▸ hb
    have pos := ((random.1 Y).mp (cells.1 Y yq)).2
    obtain_dep ⟨v,hv⟩ := show ∃ v, M.mem v Y from Classical.byContradiction
      (fun h => pos (null_sub Z nu (fun a m => (h ⟨a,m⟩).elim)))
    have eq := link ((rx v).mp hv).2.2 (CantorMass.flip ((ry v).mp hv).2.2)
    exact Z.1.eq_of_same_members x y fun a =>
      ⟨fun e => (eq a (((wa x).mp xa).2 a e)).mp e,fun e => (eq a (((wa y).mp ya).2 a e)).mpr e⟩
  obtainₛ B,jh := ⟪J × H⟫ using pairs
  exact ⟨B,jh,trans Z (cells.2.1 W pw) (trans Z le (product Z ja jh (CantorMass.refl Z J) ah))⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.RandomInput

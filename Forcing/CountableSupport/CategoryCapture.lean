import CategoryMatching
import LocalReduction

/-! A common localizer gives a common cofinal matcher. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace BaireCategory
variable {w θ U Q O I N z d l h g c κ A C L B S D V T X Y R E J F K H G i j k m n a b s x y p q r u v f e t P W γ δ α : M.Domain}
open WidthCoding

theoremₛ matches_of_capture (hw : M.IsOmega w)
    (fg : M.IsSetFunctionFromTo pairs g w w)
    (hit : Captures M w g s) : Stem.Matches_d M w s g := by
  obtain_dep ⟨t,ht,caught⟩ := hit
  intro m hm
  obtain_dep ⟨i,hi,mi,ti⟩ := above_two Z hw hm ht
  have late : ¬ M.mem i t := fun it => KP.mem_irrefl_d kp i
    (((hw.isOrdinal kp).mem hi).transitive t ti i it)
  obtain_dep ⟨x,hx,ix⟩ := fg.2.2 i hi
  exact ⟨i,hi,mi,x,hx,caught i hi late x hx ix,ix⟩

/-- Coding the finite guesses for a slalom uses the same addresses
as the anti-localization reduction. The input family is an arbitrary
set of the model, including sets added at limit stages. -/
theoremₛ matches_of_captures (hw : M.IsOmega w)
    (ord : M.IsOrdinal k) (width : M.IsSetFunctionFromTo pairs h w w)
    (small : ∀ X, M.CardinalLessOrEqual pairs X k →
      (∀ g, M.mem g X → M.IsSetFunctionFromTo pairs g w w) →
      ∃ s, Bounded pairs w h s ∧ ∀ g, M.mem g X → Captures M w g s) :
    MatchesAt_d pairs w k := by
  intro A size family
  obtain_dep ⟨E,code⟩ := codes Z hw
  obtain_dep ⟨J,H,p⟩ := plan Z hw
  obtainₛ N,space := ⟪w ⟶ w⟫ using pairs
  let ρ := (((((Definable.nilEnv w).push w).push E).push J).push H).push h
  let φ : BinarySchema 5 := {
    code := closedₛ WidthCoding.project_m (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have rel f g : φ.denote ρ f g ↔ WidthCoding.Project_d pairs w E J H h f g :=
    readₛ WidthCoding.project_sat_l pairs Z.1 ((ρ.push f).push g)
      (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨F,fn,law⟩ := ZFC.uniformize_formula_l pairs Z φ ρ (X := A) (Y := N) (by
    intro f hf
    obtain_dep ⟨g,fg,test⟩ := project_real Z hw p code width (family f hf)
    exact ⟨g,(space g).mpr fg,(rel f g).mpr test⟩)
  obtainₛ X,ran := ⟪ranₛ(F)⟫
  have graph g (hg : M.mem g X) : M.IsSetFunctionFromTo pairs g w w := by
    obtain_dep ⟨f,fg⟩ := (ran g).mp hg
    exact (space g).mp (fn.output_mem_of_pairMember fg)
  obtain_dep ⟨s,sl,all⟩ := small X (small_range Z ord size fn.1 fn.2.1 ran) graph
  obtain_dep ⟨q,fq,enc⟩ := WidthCoding.encode Z hw p code width sl
  refine ⟨q,fq,fun f hf => ?_⟩
  obtain_dep ⟨g,fg⟩ := (fn.2.1 f).mp hf
  have hg := (ran g).mpr ⟨f,fg⟩
  apply agreement Z hw enc ((rel f g).mp (law f g fg))
  exact matches_of_capture Z hw (graph g hg) (all g hg)

end BaireCategory

end InfinitaryCombinatorics.CountableSupport

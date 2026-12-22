import Formalizations.UniversalNull.ForestProductTrials
import Formalizations.UniversalNull.QuotientPanel

/-! A format gives a family of two-valued states on the entire forest
completion. Every event containing a condition of that format receives
a positive frequency bound, with a common filter of finite trials. -/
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

section
variable (K₀ : kpair_convention_l.Interpretation M)
set_predicate KeepsRows_d / keepsRows_m (w P b n I C D A S z F j Y) in M using K₀ :=
  ⟪Birth.state_sat_l(A,S,z,Y) ∧ ∀ p ∈ D, level_sat_l(w,P,b,p,n) →
    ∀ f ∈ C, records_sat_l(I,p,f) → vote_sat_l(F,f,j) →
    ∀ a ∈ A, p ∈ a → a ∈ Y⟫

set_predicate FormatPanel_d / formatPanel_m (w P b n D A S z) in M using K₀ :=
  ⟪∃ N Q O G, trials_sat_l(w,N,Q,O) ∧ panel_sat_l(A,S,z,N,G) ∧
    ∀ a ∈ A, ∀ p ∈ a, level_sat_l(w,P,b,p,n) → ∃ m ∈ w, frequent_sat_l(O,G,m,a)⟫
end

variable (hw : M.IsOmega w) (py : M.IsPowerSetOf P w) (hn : M.mem n w)
    (pn : M.IsPowerSetOf U n) (slots : M.IsCartesianProduct pairs I n U)
    (sys : System_d pairs w P X T R b D V)
include hw py hn pn slots sys

theoremₛ level_panel (labels : Cond_order_d M T R T) (hb : M.mem b T)
    (reg : Regular_d M D V A S z) (big : BooleanZF.Cba_d pairs A S z)
    (lab : LabelTrials_d pairs w T R J H L G) : FormatPanel_d pairs w P b n D A S z := by
  have fin := ZF.finite_product_l pairs zf hw ⟨n,hn,CantorMass.refl Z n⟩ (small_words Z hw hn pn) slots
  obtainₛ C,space := ⟪I ⟶ T⟫ using pairs
  obtain_dep ⟨N,Q,O,F,trials,draw,freq⟩ := row_trials Z hw hb space fin lab
  have res : Restricted_d M D V V := fun x y =>
    ⟨fun h => ⟨((sys.2.2 x y).mp h).1,((sys.2.2 x y).mp h).2.1,h⟩,fun h => h.2.2⟩
  obtainₛ B,pow := ⟪𝒫(A)⟫
  let ρ := (((((((((((Definable.nilEnv w).push w).push P).push b).push n).push I).push C).push D).push A).push S).push z).push F
  let φ : BinarySchema 11 := {
    code := closedₛ keepsRows_m (.bound 12) (.bound 11) (.bound 10) (.bound 9) (.bound 8) (.bound 7)
      (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have read j Y : φ.denote ρ j Y ↔ KeepsRows_d pairs w P b n I C D A S z F j Y :=
    readₛ keepsRows_sat_l pairs Z.1 ((ρ.push j).push Y) (.bound 12) (.bound 11) (.bound 10)
      (.bound 9) (.bound 8) (.bound 7) (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨K,fn,law⟩ := ZFC.uniformize_formula_l pairs Z φ ρ (X := N) (Y := B) (by
    intro j hj
    obtain_dep ⟨U',choices,votes⟩ := draw j hj
    obtain_dep ⟨E,base,cut⟩ := accepted_base Z hw py hn pn slots sys labels hb choices
    obtain_dep ⟨Y,state,keep⟩ := extend_directed Z hw res reg big base base.1
    exact ⟨Y,(pow Y).mpr state.1.1,(read j Y).mpr ⟨state,fun p hp lp f hf rec' vote =>
      keep p ((cut p).mpr ⟨hp,lp,f,(space f).mp hf,rec',(votes f hf).mp vote⟩)⟩⟩)
  have get j Y jy := (read j Y).mp (law j Y jy)
  refine ⟨N,Q,O,K,trials,⟨B,pow,fn,fun j Y jy => (get j Y jy).1⟩,?_⟩
  intro a ha p pa lp
  have hp := (((reg.1 a).mp ha).1 p pa).1
  obtain_dep ⟨f,ff,rec'⟩ := record Z hw py hn pn slots sys hp
  have hf := (space f).mpr ff
  obtain_dep ⟨m,hm,fr⟩ := freq f hf
  refine ⟨m,hm,frequency_mono Z trials ?_ fr⟩
  intro j hj vote
  obtain_dep ⟨Y,_,jy⟩ := fn.2.2 j hj
  exact ⟨Y,jy,(get j Y jy).2 p hp lp f hf rec' vote a ha pa⟩


end InfinitaryCombinatorics.Formalizations.UniversalNull.Forest

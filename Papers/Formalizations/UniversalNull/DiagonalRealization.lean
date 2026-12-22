import Formalizations.UniversalNull.DiagonalChecked
import Formalizations.UniversalNull.DiagonalLift
import CanonicalNames

/-! Realize the checked action on the order recomputed in the extension.
Only the old graph, not its range of reals, is used as a parameter. -/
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

section
variable (K₀ : kpair_convention_l.Interpretation M)
set_predicate Admissible_d / admissible_m (w P f g) in M using K₀ :=
  ⟪twin_sat_l(w,P,f,g) ∧ smallPre_sat_l(w,P,f) ∧ smallPre_sat_l(w,P,g)⟫

set_predicate Realizes_d / realizes_m (A T f H) in M using K₀ :=
  ⟪aut_sat_l(A,T,A,H) ∧ ∃ w P h, Formula.satisfies_isOmega_iff(w) ∧
    Formula.satisfies_isPowerSet_iff(P,w) ∧ Formula.satisfies_isFunctionFromTo_iff(h,P,P) ∧
    extends_sat_l(w,P,f,h) ∧ pullback_sat_l(P,A,h,H)⟫
end

def realization : UnarySchema 3 := {
  code := closedₛ realizes_m (.bound 3) (.bound 2) (.bound 1) .newest }

theoremₛ read_realization (η : Env M 4) : Formula.satisfies η realization.code.erase ↔
    Realizes_d pairs (η.bound 3) (η.bound 2) (η.bound 1) (η.bound 0) :=
  realizes_sat_l pairs Z.1 η (.bound 3) (.bound 2) (.bound 1) .newest

variable {N₀ : Structure.{u}} (Z' : N₀.Models ZFC) (ι : M.Domain → N₀.Domain)
  (inj : Function.Injective ι) (all : ∀ q v, N₀.mem v (ι q) ↔ ∃ x, M.mem x q ∧ ι x = v)

include Z Z' inj all in
theoremₛ realize (hw : M.IsOmega w) (py : pow P w) (a : Admissible_d pairs w P f g)
    {P' A' T' : N₀.Domain} (fact : Factor_d (pairing Z') T' A' P') :
    ∃ H, Realizes_d (pairing Z') A' T' (ι f) H := by
  have law := checked_law Z Z' ι inj all hw py
  obtain_dep ⟨w',hw',random,_⟩ := fact
  have eq := Z'.1.eq_of_same_members w' (ι w)
    (fun x => ⟨hw'.2 _ law.1.1 x,law.1.2 _ hw'.1 x⟩)
  subst w'
  have power := random.2.1.1
  obtain_dep ⟨f',g',both,ef,eg⟩ := extend_twin Z' law.1 power (law.2 P' power).1
    (check_twin Z Z' ι inj all a.1)
  have sf := checked_small Z Z' ι inj all hw law.1 py a.1.1 a.2.1 power both.1 ef
  have sg := checked_small Z Z' ι inj all hw law.1 py a.1.2.1 a.2.2 power both.2.1 eg
  obtain_dep ⟨H,aut,pull⟩ := spatial Z' random both sf sg
  exact ⟨H,aut,ι w,P',f',law.1,power,both.1,ef,pull⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.RandomInput

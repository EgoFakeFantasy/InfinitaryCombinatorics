import Formalizations.CHBracket.MixedPositions
import Formalizations.CHBracket.StrongWitness

/-!
# Every presentation at a prescribed strongly Ramsey cardinal

The premise specifies just the countable support recursion and its
last row. Properness of all stages is part of the conclusion.

Haoxuan Ye
-/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Object.Joint
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
open InfinitaryCombinatorics.Forcing InfinitaryCombinatorics.Forcing.Boolean
open Cardinal Cubical Cubical.Ramsey

variable {κ : Cardinal.{0}}
open CountableModels CountableModels.SetForcing Constructible.Universe
variable {M : Structure.{1}}
open Cubical.Ramsey.Relative Cubical.Ramsey.Relative.Alternating
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport
open Axiomatization Axiomatization.Inside

variable (I : kpair_convention_l.Interpretation M) (H : BinarySchema 5) in
set_predicate Presentation_d / presentation_m (k w X δ b F G D V) in M using I, H :=
  ⟪Formula.satisfies_isOmega_iff(w) ∧ hartogs_sat_l(X,w) ∧
    Formula.satisfies_isSuccessor_iff(δ,k) ∧
    binary_pred_anchor_l(rowₛ[δ,b,w,X,w] ,F,G,w) ∧
    entry_sat_l(k,D,F) ∧ entry_sat_l(k,V,G)⟫

variable (I : kpair_convention_l.Interpretation M) (H : BinarySchema 5) in
set_predicate Outcome_d / outcome_m (k w X δ b F G D V) in M using I, H :=
  ⟪rows_sat_l(k,w,X,δ,b,F,G,D,V) ∧ pins_sat_l(D,V,b,X,k) ∧
    witnessOrder_sat_l[counterGoal] (D,V)⟫

variable {k w X δ b F G D V : M.Domain}

theorem presentation_exists (z : M.Models ZFC) (o : M.IsOrdinal k) :
    ∃ w X δ b F G D V, Presentation_d (pairing z) history k w X δ b F G D V := by
  obtain ⟨P⟩ := Alternating.build z o
  obtain ⟨B,R,h⟩ := P.last
  exact ⟨P.ω,P.X,P.δ,P.b,P.F,P.G,B,R,P.hw,P.one,P.next,
    (history_iff z _ _ _ _ _ _).mpr P.it,h⟩

theorem every_presentation (z : M.Models ZFC) (count : Enumerated M)
    (s : StrongAt_d M k) (p : Presentation_d (pairing z) history k w X δ b F G D V) :
    Outcome_d (pairing z) history k w X δ b F G D V := by
  obtain ⟨hw,one,succ,it,h⟩ := p
  let P : Alternating.Run M k := ⟨z,w,X,δ,b,F,G,hw,one,succ,(history_iff z _ _ _ _ _ _).mp it⟩
  have last : P.Row k D V := h
  have r := (ready_iff z).mp (weaken z (rich z s))
  obtain ⟨f,onto⟩ := count
  obtain ⟨U,e,g,m⟩ := P.generic last f onto
  let A : Mixed M := ⟨⟨f,onto⟩,k,P,r,D,V,last,U,g,e,m⟩
  exact ⟨Alternating.record z P last,A.pins s,A.predict s _ fun _ n => (counter_iff.mp n).2⟩

end InfinitaryCombinatorics.Formalizations.CHBracket.Object.Joint
end

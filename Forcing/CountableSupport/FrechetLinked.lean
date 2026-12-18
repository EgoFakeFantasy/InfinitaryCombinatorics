import BoundTable
import CountableBounds

/-! Fréchet-linked pieces and common bounds for possible values of names. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace Frechet
open Bounding
variable {w X N b B R D V F K H G L p f g k n i Y S q A : M.Domain}

section
variable (I : kpair_convention_l.Interpretation M)

/-- For every internal sequence in the piece some condition forces
infinitely many of its terms into the generic. We use the equivalent
density condition, so the terms of the sequence may repeat. -/
set_predicate Linked_d / linked_m (w D V A) in M using I :=
  ⟪A ⊆ D ∧ ∀ J, Formula.satisfies_isFunctionFromTo_iff(J,w,A) →
    ∃ q ∈ D, ∀ r ∈ D, entry_sat_l(r,q,V) → ∀ n ∈ w, ∃ k ∈ w, n ∈ k ∧
      ∃ p, entry_sat_l(k,p,J) ∧ cmp_sat_l(D,V,D,r,p)⟫

set_predicate Sigma_d / sigma_m (w D V) in M using I :=
  ⟪∃ S, Formula.satisfies_cardinalLessOrEqual_iff(S,w) ∧
    (∀ p ∈ D, ∃ A ∈ S, p ∈ A) ∧ ∀ A ∈ S, Linked_d(w,D,V,A)⟫

end

section
variable (M : Structure.{u})

set_predicate Below_d / below_m (D V H i n p) in M :=
  ⟪∃ q ∈ D, entry_sat_l(q,p,V) ∧ ∃ x ∈ n, mark_sat_l(H,i,x,q)⟫

private set_predicate Bad_d / bad_m (D V H i n p) in M :=
  ⟪¬ Frechet.below_sat_l(D,V,H,i,n,p)⟫

set_predicate Ceiling_d / ceiling_m (D V H A i n) in M :=
  ⟪∀ p ∈ A, Frechet.below_sat_l(D,V,H,i,n,p)⟫
end

/-- Each coordinate has a common finite bound on *possible* readings
from every condition of a linked piece. The strengthening may depend
on both the condition and the coordinate. -/
theoremₛ ceiling (T : Table M w D V H) (linked : Linked_d pairs w D V A)
    (hi : M.mem i w) : ∃ n, M.mem n w ∧ Ceiling_d M D V H A i n := by
  apply Classical.byContradiction
  intro no
  let ρ := ((((Definable.nilEnv w).push D).push V).push H).push i
  let φ : BinarySchema 4 := {
    code := closedₛ bad_m (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have rel n p : φ.denote ρ n p ↔ Bad_d M D V H i n p :=
    readₛ bad_sat_l M Z.1 ((ρ.push n).push p)
      (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨J,fn,law⟩ := ZFC.uniformize_formula_l pairs Z φ ρ (X := w) (Y := A) (by
    intro n hn
    apply Classical.byContradiction
    intro none
    exact no ⟨n,hn,fun p hp => Classical.byContradiction fun bad =>
      none ⟨p,hp,(rel n p).mpr bad⟩⟩)
  obtain_dep ⟨q,hq,hit⟩ := linked.2 J fn
  obtain_dep ⟨r,hr,rq,x,hx,mark⟩ := T.total q hq i hi
  obtain_dep ⟨k,_,xk,p,entry,s,hs,sp⟩ := hit r hr rq x hx
  exact (rel k p).mp (law k p entry) ⟨s,hs.1,sp,x,xk,T.down r s hr hs.1 hs.2.2 i x mark⟩

end Frechet


end InfinitaryCombinatorics.CountableSupport

import Formalizations.CHBracket.HostSubmodel
import Formalizations.CHBracket.OmegaEquivalence

/-!
# Every measurable cardinal has the two ω₁-Ramsey properties

Use a normal image of the original measure. At each successor
height a single host works for every subset parameter. The argument
also yields the arbitrary hereditary parameter version.
-/

noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
open Set Filter Cardinal
open scoped Classical

open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project

variable {κ : Cardinal.{0}}

open Reflection

theorem FullFamily.focus {θ : Cardinal.{0}} (F : FullFamily κ)
    (m : MeasureAt κ) (b : κ ≤ θ) {x : Z} (h : Light θ x) :
    ∃ M : Part (host (m.unc.le.trans b)), M.X.card = κ ∧ M.Indexed κ ∧
      x ∈ M.X ∧ M.closed ∧ Nonempty (NormalFamily M.X κ) := by
  let l := m.unc.le.trans b
  have u : K κ ∈ (host l).U := (carrier_iff l).mpr ((light_k m.unc.le).increase b)
  have p : x ∈ (host l).U := (carrier_iff l).mpr h
  have a (B) (e : B ∈ (host l).U) : filteredPart F.F B ∈ (host l).U :=
    host_small l e (fun _ t => (ZFSet.mem_sep.mp t).1)
  obtain ⟨M,q,s,t,c,r⟩ := select_part m u (host_closed l) p F.F a
  exact ⟨M,q,s,t,c,⟨⟨F.F,F.many,fun A _ => F.decides A,
    fun v _ => F.diagonal v,fun B e _ => r B e⟩⟩⟩

theorem filterReflection_of_measure (m : MeasureAt κ) : FilterReflection κ := by
  obtain ⟨F⟩ := FullFamily.exists_full m
  refine ⟨m.unc,fun x h => ?_⟩
  obtain ⟨M,_,s,t,c,r⟩ := F.focus m le_rfl h
  exact ⟨_,M,t,s,c,r⟩

theorem omegaFilter_of_measure (m : MeasureAt κ) : OmegaOneRamseyFilter κ := by
  obtain ⟨F⟩ := FullFamily.exists_full m
  refine good_iff.mpr ⟨m.unc,fun ρ => ?_⟩
  let θ := max ρ κ
  have b : κ ≤ θ := le_max_right _ _
  have l := m.unc.le.trans b
  refine ⟨Order.succ θ,(le_max_left _ _).trans_lt (Order.lt_succ θ),
    isRegular_succ l,host l,host_level l,fun A a => ?_⟩
  exact F.focus m b (((light_k m.unc.le).sub m.unc.le a).increase b)

theorem omegaOne_of_measure (m : MeasureAt κ) : OmegaOneRamsey κ :=
  (omegaFilter_of_measure m).embedding

end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end

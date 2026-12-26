import InfinitaryCombinatorics.InnerModel.Guessing.CCC.InclusionSentence
import InfinitaryCombinatorics.InnerModel.Guessing.CCC.Guessing

/-! # Object formulas for the local preservation theorem

The parameters are ω, χ, χ⁺, ω₁ and cf(χ), in that order. All five
are named by check names based at the very condition being tested.
The result in the extension includes the defining relations among
them, so the specialization cf(χ) = ω uses precisely the same ordinals.
-/

noncomputable section
namespace InfinitaryCombinatorics.DoddJensen.Guessing.CCC
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Ideal
open YesMetaZFC.Model.Forcing.Internal
universe u v
variable {M : Structure.{u}}

section
variable (I : kpair_convention_l.Interpretation M)

set_predicate Parameters / parameters_m (w χ μ ν d) in M using I :=
  ⟪Formula.satisfies_isOmega_iff(w) ∧ w ∈ χ ∧ Formula.satisfies_isCardinal_iff(χ) ∧
    hartogs_sat_l(μ,χ) ∧ hartogs_sat_l(ν,w) ∧ Formula.satisfies_isCofinality_iff(d,χ)⟫

set_predicate Checks / checks_m (p w χ μ ν d a c m n e) in M :=
  ⟪check_sat_l(p,w,a) ∧ check_sat_l(p,χ,c) ∧ check_sat_l(p,μ,m) ∧
    check_sat_l(p,ν,n) ∧ check_sat_l(p,d,e)⟫

variable (pr : Bool)

set_predicate Input / input_m (w χ μ ν d B R z p a c m n e) bound in M using I :=
  ⟪Parameters(w,χ,μ,ν,d) ∧ ccc_sat_l(w,B,R,z) ∧ Checks(p,w,χ,μ,ν,d,a,c,m,n,e) ∧
    (if pr then (HasMeeting(w,ν,χ) ∧ ¬ LocalPr(w,μ,ν)) else ¬ ObjectG(w,ν,μ))⟫

set_predicate Target / target_m (w χ μ ν d) bound in M using I :=
  ⟪Parameters(w,χ,μ,ν,d) ∧ (if pr then ¬ LocalPr(w,μ,ν) else ¬ ObjectG(w,ν,μ))⟫

attribute [local simp] target_m_freeClosed in
set_predicate ForcesAt / forcesAt_m (w χ μ ν d) in M
    using I, (5 : Nat), (target_m pr), (target_m_freeClosed pr) :=
  ⟪∀ B R z, cond_order_sat_l(B,R,z) → ccc_sat_l(w,B,R,z) →
    ∀ p ∈ B, ¬ Formula.satisfies_extensionalEq_iff_eq(p,z) →
    ∃ a c m n e, Checks(p,w,χ,μ,ν,d,a,c,m,n,e) ∧
      force_at_anchor_sat_l(rowₛ[a,c,m,n,e] ,B,R,z,p,B)⟫

set_predicate ForcesLocal / forcesLocal_m () in M using I, pr :=
  ⟪∀ w χ μ ν d, Parameters(w,χ,μ,ν,d) →
    (if pr then ¬ LocalPr(w,μ,ν) else ¬ ObjectG(w,ν,μ)) → ForcesAt(w,χ,μ,ν,d)⟫

set_predicate ForcesPrAt / forcesPrAt_m () in M using I, true :=
  ⟪∀ w χ μ ν d, Parameters(w,χ,μ,ν,d) →
    HasMeeting(w,ν,χ) → ¬ LocalPr(w,μ,ν) → ForcesAt(w,χ,μ,ν,d)⟫

end

def forcesPrAt : Sentence := ⟨forcesPrAt_m,forcesPrAt_m_freeClosed⟩

def forcesLocal (pr : Bool) : Sentence := ⟨forcesLocal_m pr,forcesLocal_m_freeClosed pr⟩

abbrev forcesNotG : Sentence := forcesLocal false
abbrev forcesNotPr : Sentence := forcesLocal true

end InfinitaryCombinatorics.DoddJensen.Guessing.CCC

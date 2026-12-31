import RandomIterationLaw
import CantorNumbers
import OldReals
import StemDifference
import BasePreservation
import RandomCoding
import TracePreservation
import TraceSuccessor
import GuardedPreservation

/-! Uniformity of the null ideal in proper iterations preserving positive outer measure. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace RandomIteration
open RandomPreservation RandomCode RandomTree CantorMass RowQuotient RandomGame YesMetaZFC.SetTheory.Internal
variable {w A B C D E F G H I J K L P Q R S T U V W X Y Z' t r s u v p q x y z a b c d e f g h k l m n i j α β γ δ ν N χ o ω μ θ ψ ρ σ τ η ι ε ξ ζ : M.Domain}
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "prod" => M.IsCartesianProduct pairs
local_alias "fin" => Finite_d pairs w
local_alias "pow" => M.IsPowerSetOf
local_alias "ent" => Entry_d M
local_alias "func" => M.IsSetFunctionFromTo pairs

local_alias "mark" => Bounding.Mark_d M
local_alias "tagged" => RandomTree.Tag_d M
variable {Ω : M.Domain → Prop}
local_alias "later" => extension_l M zf B R B Ω
variable {π : M.Domain}

variable (I : kpair_convention_l.Interpretation M) in
set_predicate Small_d / small_m () bound in M using I :=
  ⟪∃ w k P, Formula.satisfies_isOmega_iff(w) ∧ hartogs_sat_l(k,w) ∧
    Formula.satisfies_isPowerSet_iff(P,w) ∧ CantorMass.non_sat_l(w,P,k)⟫

noncomputable def small : Sentence := ⟨small_m,small_m_freeClosed⟩

theoremₛ non_one (hw : M.IsOmega w) (power : pow P w) (one : M.IsHartogsNumber pairs k w)
    (size : card X k) (pos : M.MemberSubset X P ∧ ¬ Null_d pairs w P X) :
    CantorMass.Non_d pairs w P k := by
  refine ⟨one.isCardinal zf pairs,⟨X,size,(positive_iff Z).mpr pos⟩,?_⟩
  intro i hi A cap yes
  have count := CantorMass.trans Z cap ((one.2 i (one.1.mem hi)).mp hi)
  exact ((positive_iff Z).mp yes).2 (CantorMass.countable Z hw power yes.1 count)

/-- In a CH ground choose the entire old Cantor space. Its checked
copy still has size at most the first Hartogs number, and the
iteration theorem excludes every new null cover of this copy. -/
theoremₛ small_result (φ : UnarySchema 2) (spec : Definable.IsProper.{u} φ)
    (proof : Derives ZFC (keepsPositive φ)) : Definable.Result.{u} φ small true := by
  apply Definable.old_family φ spec RandomPreservation.Positive RandomPreservation.Positive
  · intro G z w a c P ch
    obtain ⟨hw,_,_,power,cont⟩ := ch
    obtain_dep ⟨l,hl⟩ := cont.2.symm (ZFC.models_zf_l z) (pairing z)
    exact ⟨P,⟨l,hl.1⟩,P,power,fun _ h => h,CantorMass.proper z hw power⟩
  · intro G z _ _ w Y b δ F K i D V U hw old it hd hv gen
    exact preserves_positive z φ proof hw old it hd hv gen
  rintro G z w k Y hw one size ⟨P,power,sub,large⟩ η
  exact (small_sat_l (pairing z) z.1 η).mpr
    ⟨w,k,P,hw,one,power,non_one z hw power one size ⟨sub,large⟩⟩

theoremₛ miller_small : Definable.Result.{u} Miller.formula small true :=
  small_result _ Miller.presentation.projections derives_miller

theoremₛ laver_small : Definable.Result.{u} Laver.formula small true :=
  small_result _ Laver.presentation.projections derives_laver

end RandomIteration
end InfinitaryCombinatorics.CountableSupport

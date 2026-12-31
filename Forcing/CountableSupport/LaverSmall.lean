import LaverSplitIteration
import BlockValue
import OldReals
import StemDifference
import FrechetPreservation
import BasePreservation
import TracePreservation
import TraceSuccessor

/-! Small simultaneous splitting and distributivity in the Laver extension. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace Laver
open YesMetaZFC.SetTheory.Descriptive Miller
variable {ω S A T B R p q r t s v u x D : M.Domain}
local_alias "order" => TreeFactor.TreeOrder_d (M := M) test ω A T S
local_alias "aux" => Miller.Poset_d pairs ω B R S
variable {X Y F J Q K L C W H E c a b i j k n l d f g h z y o P w : M.Domain}

open Characteristics

variable (I : kpair_convention_l.Interpretation M) in
set_predicate SmallRows_d / smallRows_m () bound in M using I :=
  ⟪∃ w k X, Formula.satisfies_isOmega_iff(w) ∧ hartogs_sat_l(k,w) ∧
    Formula.satisfies_cardinalLessOrEqual_iff(X,k) ∧ omegaSplit_sat_l(w,X) ∧
    Values.splitLeast_sat_l(w,k) ∧ pAt_sat_l(w,k) ∧ hAt_sat_l(w,k)⟫

noncomputable def smallRows : Sentence := ⟨smallRows_m,smallRows_m_freeClosed⟩

/-- The full power set in the ground provides one small family
splitting every row of each new sequence at once. -/
theoremₛ small_rows : Definable.Result.{u} formula smallRows true := by
  apply Definable.old_family formula presentation.projections (fun N _ => OmegaSplit_d N)
    (fun N _ => OmegaSplit_d N)
  · intro G z w a c P ch
    obtain_dep ⟨r,hr⟩ := ch.2.2.2.2.2.symm (ZFC.models_zf_l z) (pairing z)
    exact ⟨P,⟨r,hr.1⟩,omega_split_power z ch.1 ch.2.2.2.1⟩
  · intro G z _ _ w X b δ F K i D V U hw fam it hd hv gen
    exact preserves_splitting z hw fam it hd hv gen
  intro N z w k X hw one size rows η
  obtainₛ P, power := ⟪𝒫(w)⟫
  have split := BlockSplitting.least z hw one size rows
  exact (smallRows_sat_l (pairing z) z.1 η).mpr
    ⟨w,k,X,hw,one,size,rows,split,ph_of_small_s z hw power one split⟩

end Laver
end InfinitaryCombinatorics.CountableSupport

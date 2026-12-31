import SacksPPoint
import OldReals
import StemDifference
import WeakIteration
import UniformSplit

/-! Reaping and a small P-point base in the Sacks extension. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace Sacks
open BinaryTree RowQuotient YesMetaZFC.SetTheory.Descriptive
variable {w A T B S p q r x y t s v u n a b i k m f g H D E J X Y L j z P F Q C W K V R G U : M.Domain}
local_alias "poset" => BinaryTree.Order pairs w B S A T false

variable (I : kpair_convention_l.Interpretation M) in
set_predicate PointOne_d / pointOne_m () bound in M using I :=
  ⟪∃ w k X, Formula.satisfies_isOmega_iff(w) ∧ hartogs_sat_l(k,w) ∧
    Formula.satisfies_cardinalLessOrEqual_iff(X,k) ∧ pBase_sat_l(w,X) ∧
    Values.reapLeast_sat_l(w,k)⟫

noncomputable def pointOne : Sentence := ⟨pointOne_m,pointOne_m_freeClosed⟩

/-- Start with the CH construction of a P-point base. Its checked
image reaps all new sets and still has size at most the first
uncountable cardinal. -/
theoremₛ small_point : Definable.Result.{u} formula pointOne true := by
  apply Definable.old_family formula presentation.projections
    (fun _ z => PBase_d (pairing z)) (fun _ z => PBase_d (pairing z))
  · intro G z w k c P ch
    have ⟨hw,one,_,py,cont⟩ := ch
    have zf' := ZFC.models_zf_l z
    obtain_dep ⟨X,sub,base⟩ := PPoint.of_ch z hw one py cont
    obtain_dep ⟨f,hf⟩ := cont.2.symm zf' (pairing z)
    obtain_dep ⟨j,hj⟩ := ZF.exists_inclusionInjection zf' (pairing z) sub
    exact ⟨X,ZF.exists_compositionInjection zf' (pairing z) hj hf.1,base⟩
  · intro G z _ _ w X b δ F K i D V U hw fam it hd hv gen
    exact preserves_pbase z hw fam it hd hv gen
  intro N z w k X hw one size base η
  have r := (small_br z hw one size (PBase_d.reaping z hw base)).2
  exact (pointOne_sat_l (pairing z) z.1 η).mpr ⟨w,k,X,hw,one,size,base,r⟩

theoremₛ derives_small_point : Derives ZFC (Definable.properResult formula pointOne) :=
  Definable.derives_proper_result _ _ presentation.projections small_point

end Sacks
end InfinitaryCombinatorics.CountableSupport

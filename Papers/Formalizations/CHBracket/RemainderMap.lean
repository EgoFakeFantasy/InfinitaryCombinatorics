import YesMetaZFC.SetTheory.Ord.Arithmetic.Comparison
import YesMetaZFC.SetTheory.Ord.Natural
import YesMetaZFC.Model.SetTheory.Nonstandard.StandardCut.Numeral
import Formalizations.CHBracket.ObjectStatement
import Formalizations.CHBracket.World

/-!
# Reducing a countable colouring modulo a positive integer

The remainder map is a set function in the model. Ordinal division
on its natural numbers fixes the arithmetic convention, even when
the model is externally ill-founded.
-/

noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Object
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
open InfinitaryCombinatorics.Forcing InfinitaryCombinatorics.Forcing.Boolean
open Cardinal

namespace Unordered
variable {M : Structure.{1}} (I : kpair_convention_l.Interpretation M)

set_predicate Remainder_d / remainder_m (w d F u r) in M using I :=
  ⟪∃ n ∈ w, Formula.satisfies_orderedPairMem_iff(u,n,F) ∧
    ∃ q, Formula.satisfies_isOrdinalDivision_iff(n,d,q,r)⟫

variable {E w d F : M.Domain}

theorem remainders (zf : M.Models ZF) (hw : M.IsOmega w) (hd : M.mem d w)
    (pos : ∃ a, M.mem a d) (f : M.IsSetFunctionFromTo I F E w) :
    ∃ G, M.IsSetFunctionFromTo I G E d ∧ ∀ u, M.mem u E → ∀ n, M.mem n w →
      M.PairMember I u n F → ∀ q r, M.IsOrdinalDivision I n d q r → M.PairMember I u r G := by
  have hExt := zf.1
  have ow := hw.isOrdinal (ZF.modelsKP zf)
  obtainₛ G, g, read := ⟪u ∈ E ↦ r ∈ d | remainder_sat_l(w,d,F,u,r)⟫ using I
  case total =>
    intro u hu
    obtain ⟨n,hn,e⟩ := f.2.2 u hu
    obtain ⟨q,r,h,_⟩ := ZF.ordinalDivision_existsUnique_pair zf I (ow.mem hn) (ow.mem hd) pos
    exact ⟨r,n,hn,e,q,h⟩
  case unique =>
    rintro u _ r s ⟨n,hn,e,q,a⟩ ⟨m,_,e',p,b⟩
    obtain rfl := f.1.2 _ _ _ e e'
    obtain ⟨_,_,_,uniq⟩ := ZF.ordinalDivision_existsUnique_pair zf I (ow.mem hn) (ow.mem hd) pos
    exact (uniq q r a).2.trans (uniq p s b).2.symm
  case bound =>
    rintro _ _ _ ⟨_,_,_,_,h⟩
    exact h.2.1
  exact ⟨G,g,fun u hu n hn e q r h => (read u r).mpr ⟨hu,n,hn,e,q,h⟩⟩

theorem progression (zf : M.Models ZF) (hw : M.IsOmega w) (hd : M.mem d w)
    {r q : M.Domain} (hr : M.mem r d) (hq : M.mem q w) :
    ∃ n, M.mem n w ∧ M.IsOrdinalDivision I n d q r := by
  have ow := hw.isOrdinal (ZF.modelsKP zf)
  obtain ⟨p,hp,_⟩ := ZF.ordinalMultiplication_existsUnique zf I d (ow.mem hq)
  obtain ⟨n,hn,_⟩ := ZF.ordinalAddition_existsUnique zf I p ((ow.mem hd).mem hr)
  have pw := ZF.ordinalMultiplication_mem_omega zf I hw hd hq hp
  exact ⟨n,ZF.ordinalAddition_mem_omega zf I hw pw (ow.transitive d hd r hr) hn,
    ow.mem hq,hr,p,hp,hn⟩

end Unordered

end InfinitaryCombinatorics.Formalizations.CHBracket.Object

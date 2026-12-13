import Formalizations.R0.UniformMAD
import InfinitaryCombinatorics.MAD.Partition

/- Compatibility names for the paper. -/
namespace InfinitaryCombinatorics.Formalizations.R0
export InfinitaryCombinatorics.MADTheory (
  AlmostEqual
  finite_change_inter
  finite_change_mad
  partitionOwner
  partitionPart
  partitionPart_almostEqual
  partitionPart_infinite
  partitionPart_disjoint
  partitionPart_cover
  exists_equiv_almostMatching)
namespace AlmostEqual
export InfinitaryCombinatorics.MADTheory.AlmostEqual (refl symm trans preimage infinite_iff)
end AlmostEqual
end InfinitaryCombinatorics.Formalizations.R0

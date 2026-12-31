import Formalizations.CHBracket.MixedTailChain
import Formalizations.CHBracket.FusionTop
import Formalizations.CHBracket.StageTop

/-!
# Protected quotient fusion for arbitrary internal sequences

The initial budget and the terms, but not necessarily the sequence, come
from the ground structure. The conclusion is evaluated in the extension.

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

namespace Mixed
variable (A : Mixed M)
open Cuts YesMetaZFC.SetTheory.InnerModel

namespace Setup
variable {A : Mixed M} {d : M.Domain} {c : A.N.Domain} (t : A.Setup d c)
open Independent

namespace Product
variable {t : A.Setup d c} (P : t.Product)
variable {p q B U V H W : A.N.Domain} {r s x y z a b i j X Y : M.Domain}
open ReadingRows Axiomatization
variable {g₀ : t.GradingData} {i₀ m₀ n₀ r₀ p₀ q₀ F₀ C₀ : M.Domain}
variable {F C Z n j' i' p' q' : A.N.Domain}

theorem quotient_fusion (h : t.Coded g₀) : P.system.Fusion g₀.actual := by
  obtain ⟨iv,iv'⟩ := t.intervals h
  have fus := t.fusing h
  intro F seq n p e C b d' k
  obtain ⟨n₀,hn,rfl⟩ := (A.map.full A.P.ω _).mp (seq.fn.input_mem_of_pairMember e)
  have hp := seq.fn.output_mem_of_pairMember e
  obtain ⟨p₀,_,rfl⟩ := (P.tail _).mp hp
  obtain ⟨C₀,m,rfl⟩ := pull_budget (g₀ := g₀) b
  obtain ⟨F₀,u⟩ := P.sequence_table F
  have chain := P.table_chain iv' seq u
  have hit := (u _ hn _).mpr ⟨hp,e⟩
  obtain ⟨r,l,g,o⟩ := (root_generic (t := t)).fuse chain iv t.amalgamation.2.1
      fus.support₁ fus.first m (pull_back (g₀ := g₀) d') hn hit (by
        intro i ei ia j hj v
        exact P.table_final iv' seq u ei ia hj e
          (k _ (A.mem_iff.mpr ei) _ (A.mem_iff.mpr hj) (A.entry_iff.mp v)))
  refine ⟨_,P.tail_read.mpr l,A.save_iff.mp g,?_⟩
  intro j q v
  obtain ⟨j₀,hj,rfl⟩ := (A.map.full A.P.ω _).mp (seq.fn.input_mem_of_pairMember v)
  have hq := seq.fn.output_mem_of_pairMember v
  obtain ⟨q₀,_,rfl⟩ := (P.tail _).mp hq
  exact P.mod_order.mpr (o _ hj _ ((u _ hj _).mpr ⟨hq,v⟩))

end Product
end Setup
end Mixed
end InfinitaryCombinatorics.Formalizations.CHBracket.Object.Joint
end

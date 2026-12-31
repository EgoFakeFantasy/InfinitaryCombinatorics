import Formalizations.CHBracket.ArrayContinuity
import Formalizations.CHBracket.PackingFinite
import Formalizations.CHBracket.MixedTailBoard

/-!
# Continuous product reading in the mixed extension

The first bit coordinate is the critical Sacks coordinate. Every
coordinate used by the resulting tree is revisited cofinally, including
each active tail coordinate in a support of a node.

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
open Cuts.Reading Cuts.Packing
variable {Q R O G h a' b' : A.N.Domain} {K L N E I D T : M.Domain}
variable {C₁ A₀ U₀ V₀ B₀ T₀ a₀ b₀ j₀ t₀ v₀ : M.Domain}
variable {r' s' t' v' x' y' : A.N.Domain}
open Cuts.Arrays

theorem inhabited : ∃ p, A.N.mem p P.Q := by
  obtain ⟨a,h⟩ := (root_generic (t := t)).inhabited
  have l := (root_generic (t := t)).has _ h
  exact ⟨A.e a,P.tail_read.mpr ⟨l.1,a,h,t.T.first.self l⟩⟩

theorem tree_at (u : t.Coded g₀) (e : P.Complete H) (hp : A.N.mem p P.Q) :
    ∃ K T, ReadingTree P.system g₀.actual H p K T :=
  reading_tree A.map.nat P.sq e.2.2.1 g₀.active (counted u) hp

theorem continuous_reading (u : t.Coded g₀) (e : P.Complete H) :
    ∃ p K T C, ReadingTree P.system g₀.actual H p K T ∧
      Arrays.Represents (S := A.N) (A.e A.P.ω) (A.e A.length) H K T C ∧
      Arrays.Continuous (S := A.N) (A.e A.P.ω) (A.e A.length) K (A.e d) C := by
  obtain ⟨p,hp⟩ := P.inhabited
  obtain ⟨K,T,h⟩ := P.tree_at u e hp
  obtain ⟨C,c⟩ := Arrays.graph A.map.zfc e.2.2.1 (A.e A.P.ω) (A.e A.length) K T
  exact ⟨p,K,T,C,h,c,h.continuous P.sq e.2.2.1 c⟩

end Product
end Setup
end Mixed
end InfinitaryCombinatorics.Formalizations.CHBracket.Object.Joint
end

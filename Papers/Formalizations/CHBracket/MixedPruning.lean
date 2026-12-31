import Formalizations.CHBracket.ArrayImages
import Formalizations.CHBracket.MixedReadingTree
import Formalizations.CHBracket.MixedArrayFusion

/-!
# Product reading with realization of pruned images

The input and output schedules of a composite pruning may agree
even when the intermediate schedule is different. This allows the
two-color construction and the choice of tests to be made separately.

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

theorem force_image (u : t.Coded g₀) {K T Z : A.N.Domain}
    (b : ReadingTree P.system g₀.actual H p K T)
    (h : Pruning (S := A.N) t.successorOrder.k (A.e A.P.ω) K K Z) :
    ∃ r, Arrays.Inside P.system (A.e A.P.ω) T Z r ∧ t.successorOrder.Le r p :=
  b.force_image t.checked_combines P.joins (P.quotient_fusion u) h

theorem product_reading (u : t.Coded g₀) (e : P.Complete H) :
    ∃ p K T C, ReadingTree P.system g₀.actual H p K T ∧
      Arrays.Represents (S := A.N) (A.e A.P.ω) (A.e A.length) H K T C ∧
      Arrays.Continuous (S := A.N) (A.e A.P.ω) (A.e A.length) K (A.e d) C ∧
      ∀ Z, Pruning (S := A.N) t.successorOrder.k (A.e A.P.ω) K K Z →
        ∃ r, Arrays.Inside P.system (A.e A.P.ω) T Z r ∧ t.successorOrder.Le r p := by
  obtain ⟨p,K,T,C,b,f,c'⟩ := P.continuous_reading u e
  exact ⟨p,K,T,C,b,f,c',fun _ h => P.force_image u b h⟩

end Product
end Setup
end Mixed
end InfinitaryCombinatorics.Formalizations.CHBracket.Object.Joint
end

import Formalizations.CHBracket.SelectionUniform
import Formalizations.CHBracket.MixedReadingTree

/-!
# Simultaneous first-coordinate splits in the mixed extension

All address, palette and countability statements here refer to the
extension itself. The partition classes need no regularity assumption.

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
open Cuts.Arrays Cuts.Arrays.Selection

theorem uniform_cover (u : t.Coded g₀) (e : P.Complete H) :
    ∃ p K T C X Y J G, ReadingTree P.system g₀.actual H p K T ∧
      Arrays.Represents (S := A.N) (A.e A.P.ω) (A.e A.length) H K T C ∧
      Arrays.Continuous (S := A.N) (A.e A.P.ω) (A.e A.length) K (A.e d) C ∧
      Selection.Coordinates (S := A.N) (A.e A.P.ω) t.successorOrder.k (A.e A.length) K X Y ∧
      UniformTails A.map.zfc (A.e A.P.ω) X Y K (A.e A.length) (A.e d) C J G := by
  obtain ⟨p,K,T,C,b,r,f⟩ := P.continuous_reading u e
  have fin : Finite_d (pairing A.map.zfc) (A.e A.P.ω) (A.e d) :=
    ⟨A.e d,A.mem_iff.mpr t.table.hd,
      ZF.exists_inclusionInjection (ZFC.models_zf_l A.map.zfc) _ (fun _ h => h)⟩
  obtain ⟨X,Y,J,G,k,g⟩ := uniform_pairs b f fin
  exact ⟨p,K,T,C,X,Y,J,G,b,r,f,k,g⟩

end Product
end Setup
end Mixed
end InfinitaryCombinatorics.Formalizations.CHBracket.Object.Joint
end

import Formalizations.CHBracket.RegisterCover
import Formalizations.CHBracket.MixedSeeds

/-!
# All seed labels and finite requests in the mixed quotient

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
open Cuts.Arrays Cuts.Arrays.Selection Cuts.Arrays.Testing

theorem registers (u : t.Coded g₀) (e : P.Complete H)
    (base : Last.Base (pairing A.map.zfc) (A.e A.P.ω) (A.e A.P.X) (A.e E) (A.e L)) :
    ∃ a b, A.N.mem a (A.e d) ∧ A.N.mem b (A.e d) ∧
      ∃ p Z O F G, Testing.Cover P.system g₀.actual (A.e A.P.X) (A.e E) (A.e L) H p a b Z O F G := by
  obtain ⟨p,K,T,D,R,J,a,b,ha,hb,v,z⟩ := P.seeds u e base
  obtain ⟨_,_,h⟩ := P.escape_control u
  exact ⟨a,b,ha,hb,p,Testing.cover v h t.checked_combines (t.intervals u).2 A.map.first base z⟩

end Product
end Setup
end Mixed
end InfinitaryCombinatorics.Formalizations.CHBracket.Object.Joint
end

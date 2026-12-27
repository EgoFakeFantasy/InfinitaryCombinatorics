import Formalizations.CHBracket.IndexedNames
import Formalizations.CHBracket.OpenSeparation

/-!
# Open tests from only countable closure

One labelling of the vertices witnesses both reflection and
separation. Countable families can be new. Larger ones are allowed
if all generators have codes in one internal κ-indexed table.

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
open Axiomatization
variable {F β : M.Domain}
open Palette Cuts.Reflection
variable {N K : M.Domain} {D X' : t.T.M₀.X.Domain}
    {Z : A.N.Domain}
open Axiomatization
variable {J : Cuts.TransitiveModel M}
open Axiomatization.Inside Cuts.Reading

def Reflected (H Z : A.N.Domain) :=
  ∃ J, P.OpenColumns H Z J ∧
    Separates_d (S := A.N) (A.e A.length) (A.e t.T.W.D) P.Q (A.e t.T.first.R) Z J

theorem reflected_of_name (cl : t.Ranked) (g : P.Graph H)
    (u : SmallName (t := t) t.T.M₁ X Z Y β F) : P.Reflected H Z := by
  obtain ⟨T,k,v⟩ := P.generators_of_name u
  exact P.separated_of_refinement cl g k v

theorem reflected_of_index (cl : t.Ranked) (g : P.Graph H)
    (idx : t.T.M₁.Indexed A.length X F)
    (a : ∃ x, M.mem x X) (s : A.N.MemberSubset Z (A.e X)) (sm : A.SmallFamily Z) :
    P.Reflected H Z := by
  obtain ⟨W,γ,R,v⟩ := P.indexed_name cl idx a s sm
  exact P.reflected_of_name cl g v

theorem countable_reflection (cl : t.Ranked) (g : P.Graph H)
    (z : Basic_d (S := A.N) (A.e A.length) P.Q Z)
    (sm : A.N.CardinalLessOrEqual (pairing A.map.zfc) Z (A.e A.P.ω)) :
    P.Reflected H Z := by
  obtain ⟨X,k,_,s⟩ := P.generator_domain z
  obtain ⟨W,γ,R,v⟩ := P.countable_name cl k s sm
  exact P.reflected_of_name cl g v

end Product
end Setup
end Mixed
end InfinitaryCombinatorics.Formalizations.CHBracket.Object.Joint
end

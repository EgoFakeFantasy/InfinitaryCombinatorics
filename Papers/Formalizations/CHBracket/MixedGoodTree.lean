import Formalizations.CHBracket.SelectionGoodTree
import Formalizations.CHBracket.MixedArrayFusion
import Formalizations.CHBracket.ArrayImages

/-!
# The two-color tree and its further prunings in the mixed extension

Choose the two colors once for each supported input schedule.
Every ordered pruning back from the host schedule then gives
a live condition on the composite image.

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

theorem good_tree (u : t.Coded g₀) (e : P.Complete H) :
    ∃ p K T, ReadingTree P.system g₀.actual H p K T ∧
      ∀ D, Selection.Input (S := A.N) (A.e A.P.ω) t.successorOrder.k D K →
        ∃ a b Z, A.N.mem a (A.e d) ∧ A.N.mem b (A.e d) ∧
          GoodTree (S := A.N) t.successorOrder.k (A.e A.P.ω) (A.e A.length) H K T D Z a b ∧
          ∀ F, Pruning (S := A.N) t.successorOrder.k (A.e A.P.ω) K D F →
            ∃ U r, Composition (S := A.N) F Z U ∧ Arrays.Inside P.system (A.e A.P.ω) T U r ∧
              t.successorOrder.Le r p := by
  obtain ⟨p,K,T,C,X,Y,h,c',v⟩ := P.configurations u e
  refine ⟨p,K,T,h,?_⟩
  intro D input
  obtain ⟨R,n,s,a,b,ha,hb,l⟩ := v D
  obtain ⟨Z,g⟩ := Selection.good_tree h P.sq e.2.2.1 c' input l
  exact ⟨a,b,Z,ha,hb,g,fun _ f =>
    h.force_composite t.checked_combines P.joins (P.quotient_fusion u) f g.pruning⟩

end Product
end Setup
end Mixed
end InfinitaryCombinatorics.Formalizations.CHBracket.Object.Joint
end

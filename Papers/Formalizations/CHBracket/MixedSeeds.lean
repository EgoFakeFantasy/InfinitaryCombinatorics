import Formalizations.CHBracket.TestingDivergence
import Formalizations.CHBracket.MixedGroundTests
import Formalizations.CHBracket.MixedGoodTree

/-!
# A single test tree with a seed for each infinite test family

The same tree and the same directed colors work for every infinite
subset of the given test set in the extension.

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

theorem seeds (u : t.Coded g₀) (e : P.Complete H) (base : Last.Base (pairing A.map.zfc) (A.e A.P.ω) (A.e A.P.X) (A.e E) (A.e L)) :
    ∃ p K T D R J a b, A.N.mem a (A.e d) ∧ A.N.mem b (A.e d) ∧
      TestTree P.system g₀.actual H p K T (A.e E) D R J a b ∧
      ∀ U, A.N.MemberSubset U (A.e E) → ¬ Finite_d (pairing A.map.zfc) (A.e A.P.ω) U →
        ∃ q, Testing.Seed P.system (A.e A.P.ω) T D R J p U q := by
  obtain ⟨p,K,T,h,v⟩ := P.good_tree u e
  have zf' := ZFC.models_zf_l A.map.zfc
  obtain ⟨U,m⟩ := base.witness
  obtain ⟨sub,inf⟩ := base.families _ m
  have ne : ∃ x, A.N.mem x (A.e E) := by
    by_contra no
    exact inf (ZF.finite_empty_l (pairing A.map.zfc) zf' A.map.nat
      (fun _ l' => no ⟨_,sub _ l'⟩))
  have host : Fn0_d (A.e A.P.ω) t.successorOrder.k K := retarget A.map.zfc h.schedule.1
    (fun _ _ g => g₀.actual.below (h.active g))
  obtain ⟨D,R,j⟩ := program A.map.zfc A.map.nat host h.first base.small ne
  obtain ⟨a,b,J,ha,hb,d',_⟩ := v _ j.input
  have tree : TestTree P.system g₀.actual H p K T (A.e E) D R J a b := ⟨h,j,d'⟩
  exact ⟨p,K,T,D,R,J,a,b,ha,hb,tree,
    fun _ l' g => tree.seed t.checked_combines P.joins (P.quotient_fusion u) l' g⟩

end Product
end Setup
end Mixed
end InfinitaryCombinatorics.Formalizations.CHBracket.Object.Joint
end

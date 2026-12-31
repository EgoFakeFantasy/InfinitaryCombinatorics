import Formalizations.CHBracket.ArrayPredensity
import Formalizations.CHBracket.PackingFinite
import Formalizations.CHBracket.MixedBranches
import Formalizations.CHBracket.MixedTailFusion

/-!
# Realizing splitting trees in the mixed quotient

The two hypotheses on amalgamation refer to different orders.
Canonical joins are formed in the checked iteration and their
predensity is then transferred to the quotient.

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

theorem lift_join {x y z : M.Domain} :
    t.T.first.Join x y z ↔ t.successorOrder.Join (A.e x) (A.e y) (A.e z) := by
  let ρ : Env M 5 := ⟨![t.T.first.B,t.T.first.R,x,y,z],fun _ => x⟩
  exact (branchJoin_sat_l A.P.z.1 ρ (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4)).symm.trans
    ((delta0_image_l A.e A.map.inj A.map.full (branchJoin_delta ..) ρ).trans
      (branchJoin_sat_l A.map.zfc.1 _ _ _ _ _ _))

theorem joins : Joins P.system := by
  intro p q r hp hq hr u
  obtain ⟨z,m,rfl⟩ := (P.tail _).mp hp
  obtain ⟨x,_,rfl⟩ := (P.tail _).mp hq
  obtain ⟨y,_,rfl⟩ := (P.tail _).mp hr
  exact P.join_in_quotient m ((lift_join (t := t)).mpr u)

theorem realize_tree (h : t.Coded g₀) {K T o : A.N.Domain}
    (b : SplittingTree P.system g₀.actual K T)
    (empty : ∀ z, ¬ A.N.mem z o) (v : Arrays.Node_d (S := A.N) T o o p) :
    ∃ q, Realizes P.system (A.e A.P.ω) T q ∧ t.successorOrder.Le q p :=
  b.realize t.checked_combines P.joins (P.quotient_fusion h) empty v

theorem realize_reading (h : t.Coded g₀) {K T : A.N.Domain}
    (b : ReadingTree P.system g₀.actual H p K T) :
    ∃ q, Realizes P.system (A.e A.P.ω) T q ∧ t.successorOrder.Le q p := by
  obtain ⟨o,empty,m⟩ := b.omega.1.1
  obtain ⟨q,v⟩ := b.node m (x := o) (fun _ e => e)
  obtain rfl := b.base v empty
  exact P.realize_tree h b.splitting empty v

end Product
end Setup
end Mixed
end InfinitaryCombinatorics.Formalizations.CHBracket.Object.Joint
end

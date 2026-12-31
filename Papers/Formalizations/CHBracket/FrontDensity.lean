import Formalizations.CHBracket.FrontOpen
import Formalizations.CHBracket.TailReduction

/-!
# From pointwise density to every finite protected front

Both assumptions concern one address at a time. They make no reference
to a protection budget, a tree, or a chain of quotient conditions.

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

def LocalDensity (K : M.Domain) (B Z O F G U : A.N.Domain) :=
  ∀ Y, P.Address Z O Y →
    P.system.DirectedTests (A.e A.P.X) (A.e K) Z F G Y U ∧
      ∀ q, A.N.mem q P.Q → t.successorOrder.Le q B →
        ∃ s, A.N.mem s P.Q ∧ t.successorOrder.Le s q ∧
          ∃ r, A.N.mem r Y ∧ P.Terminal K Z F G r U s

def DenseLabels (H : A.N.Domain) (K L : M.Domain) :=
  ∃ a b, A.N.mem a (A.e d) ∧ A.N.mem b (A.e d) ∧ ∃ B Z O F G, P.OpenData K L B Z O F G ∧
    ∀ V U, (∀ z, A.N.mem z V ↔ z = a ∨ z = b) → Independent.Join_d (S := A.N) P.B P.V H V U →
      P.LocalDensity K B Z O F G U

theorem local_of_dense (u : t.Coded g₀) (hb : A.N.mem B P.Q)
    (j : Independent.Join_d (S := A.N) P.B P.V H V U)
    (e : P.LocalDensity K B Z O F G U) : P.LocalRequests g₀ K B Z O F G U := by
  intro p hp pb C f b Y y
  obtain ⟨v,x⟩ := e Y y
  exact P.system.resolve A.map.nat t.checked_combines (t.intervals u).2 P.sq P.order j hp f b v
    (fun _ m l => x _ m (t.successorOrder.trans (P.system.has m)
      (P.system.has hp) (P.system.has hb) l pb))

theorem finite_of_dense (u : t.Coded g₀) (e : P.DenseLabels H K L) : P.FiniteFronts g₀ H K L := by
  obtain ⟨a,b,i,k,B,Z,O,F,G,o,v⟩ := e
  exact ⟨a,b,i,k,B,Z,O,F,G,o,fun _ _ m j =>
    P.requests (P.local_of_dense u o.root j (v _ _ m j))⟩

end Product
end Setup
end Mixed

open Axiomatization Axiomatization.Inside

def DenseSelection :=
  ∀ {M : Structure.{1}} (A : Mixed M) (K L : M.Domain),
    Last.Base (pairing A.map.zfc) (A.e A.P.ω) (A.e A.P.X) (A.e K) (A.e L) →
      ∀ {d c} (t : A.Setup d c), t.Closed →
        ∀ g : t.GradingData, t.Coded g →
          ∀ (P : t.Product) {H}, P.Complete H → P.DenseLabels H K L

theorem finite_of_dense (u : DenseSelection) : FiniteSelection := by
  intro M A K L b d c t h g v P H j
  exact P.finite_of_dense v (u A K L b t h g v P j)

theorem derive_dense (u : DenseSelection) : Derives strongTheory (forceable noGoal) :=
  derive_finite (finite_of_dense u)

theorem via_dense (u : DenseSelection) (h : Consistent strongTheory) : Separation :=
  via_finite (finite_of_dense u) h

end InfinitaryCombinatorics.Formalizations.CHBracket.Object.Joint
end

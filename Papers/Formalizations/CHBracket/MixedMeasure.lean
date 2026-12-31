import Formalizations.CHBracket.MeasureSetup
import Formalizations.CHBracket.ColorReduction

/-!
# Combining closed transfer with the exact strongly Ramsey ground theory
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
open Axiomatization Axiomatization.Inside

theorem strong_of_model (n : M.Models strongTheory) (count : Enumerated M) :
    ∃ A : Mixed M, A.Strong := by
  have z : M.Models ZFC := ⟨n.1,fun _ t => n.2 _ (.inr t)⟩
  have a := n.2 hasStronglyRamsey (.inl rfl)
  rw [at_env _ M.nonempty.some] at a
  obtain ⟨k,h⟩ := (hasStrong_sat_l _ z.1 _).mp a
  have r := (ready_iff z).mp (weaken z (rich z h))
  obtain ⟨P⟩ := Alternating.build z r.2.1.2.1.1.1
  obtain ⟨D,V,last⟩ := P.last
  obtain ⟨f,onto⟩ := count
  obtain ⟨g,e,gen,v⟩ := P.generic last f onto
  exact ⟨⟨⟨f,onto⟩,k,P,r,D,V,last,g,gen,e,v⟩,h⟩

end Mixed

theorem consistent_measure (h : Consistent strongTheory) :
    ∃ (M : Structure.{1}) (A : Mixed M), M.Models strongTheory ∧
      GenericExtension M A.N ∧ A.N.Models common ∧ A.Strong ∧ A.FullTransfer := by
  obtain ⟨M,n,u⟩ := ground (.inr (.zf .extensionality)) h
  obtain ⟨A,s⟩ := Mixed.strong_of_model n u
  exact ⟨M,A,n,A.extension,A.common_model,s,A.full_transfer s⟩

def ClosedSelection :=
  ∀ {M : Structure.{1}} (A : Mixed M), A.Strong →
    ∃ X, Light_d (pairing A.P.z) A.length X ∧
      ∀ {d c} (t : A.Setup d c), M.mem X t.T.W.U → t.Closed →
        ∀ (P : t.Product) {H}, P.Transfers H → t.Wins

theorem derive_closed (u : ClosedSelection) : Derives strongTheory (forceable noGoal) := by
  apply derive_countable (.inr (.zf .extensionality))
  intro N n count
  have z : N.Models ZFC := ⟨n.1,fun _ t => n.2 _ (.inr t)⟩
  obtain ⟨A,s⟩ := Mixed.strong_of_model n count
  refine (forceable_iff _ z.1).mpr ⟨A.D,A.V,witness_of_all z count (A.P.stable A.last).1.order
    ⟨A.P.b,(A.P.stable A.last).1.base⟩ ?_⟩
  intro U gen
  obtain ⟨e,m⟩ := A.P.ground A.last gen
  let B : Mixed N := { A with U := U, gen := gen, e := e, map := m }
  obtain ⟨X,l,w⟩ := u B s
  apply B.colors_goal
  intro d i a c p
  obtain ⟨k,rfl,t,x,h,P,H,g⟩ := B.full_transfer s d i a c p X l
  exact t.thin (w t x h P g)

theorem via_closed (u : ClosedSelection) (h : Consistent strongTheory) : Separation :=
  transfer_of_derivation (fun _ k => .inr k) (derive_closed u) h

end InfinitaryCombinatorics.Formalizations.CHBracket.Object.Joint
end

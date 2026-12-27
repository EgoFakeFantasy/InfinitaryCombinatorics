import Formalizations.CHBracket.ListedFronts

/-!
# The internal list condition for the countably closed version

For the ground test family both the tokens and the targets can
be put in the old rank. It suffices to work with a source containing
the rank enumeration. This theorem isolates a sufficient condition
for the weaker theory.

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
open Axiomatization Axiomatization.Inside

open YesMetaZFC.SetTheory.InnerModel
open Cuts Fan InfinitaryCombinatorics.CountableSupport.BinaryTree

namespace Mixed
variable (A : Mixed M)

theorem ranked_tests_in {B T K z L V : M.Domain}
    (v : V_d (pairing A.P.z) A.length V)
    (t : Fan.Catalogue (pairing A.P.z) A.P.ω B T K z L) :
    M.mem K V ∧ M.mem L V := by
  have f := ZFC.models_zf_l A.P.z
  have l := A.ready.2.1.2.1.isLimitOrdinal
  have w := A.P.omega_lt A.ready.2.1
  have a := ZF.v_ordinal_mem_l _ f v w
  have u := two_nat A.P.z A.P.hw t.digits
  have b := ZF.v_ordinal_mem_l _ f v (A.ready.1.1.1 _ w _ u)
  have power {X Y} (x : M.mem X V) (s : ∀ y, M.mem y Y → M.MemberSubset y X) :
      M.mem Y V := by
    obtain ⟨P,p⟩ := ZF.exists_powerSet f X
    exact v_subset_mem_l _ v (v_power_mem_l _ v l x p) (fun _ m => (p _).mpr (s _ m))
  obtain ⟨P,p⟩ := KP.kprod_exists_l A.ground_kp A.P.ω B
  have r : M.mem T V := by
    apply power (ZF.v_product_mem_l _ f v l a b p)
    intro F m y h
    obtain ⟨n,j,e⟩ := (t.space _).mp m
    obtain ⟨i,k,x,q,d⟩ := (fn0_of_function_l A.ground_kp e).1 _ h
    exact (p _).mpr ⟨_,(A.P.hw.isOrdinal A.ground_kp).transitive _ j _ k,_,q,d⟩
  have k : M.mem K V := power r (fun _ m => ((t.codes _).mp m).1)
  exact ⟨k,power k (fun _ m => ((t.targets _).mp m).1)⟩

end Mixed

def ListedSelection :=
  ∀ {M : Structure.{1}} (A : Mixed M) {d c V K L} (t : A.Setup d c),
    t.Catalogue V → M.mem K V → M.mem L V →
    Last.Base (pairing A.map.zfc) (A.e A.P.ω) (A.e A.P.X) (A.e K) (A.e L) →
      ∀ {g : t.GradingData}, t.Coded g → ∀ (P : t.Product) {H}, P.Complete H →
        P.ListedStates H K L

theorem Mixed.colors_of_listed (A : Mixed M) (h : ListedSelection) : A.Colors := by
  obtain ⟨B,T,K,z,L,u⟩ := Fan.catalogue A.P.z A.P.hw
  have b := A.checked_base u
  apply A.signed_colors (u.small A.P.z (A.P.omega_lt A.ready.2.1)) (A.ground_tests u)
  intro d i a c p
  have zf' := ZFC.models_zf_l A.P.z
  have l : Light_d (pairing A.P.z) A.length A.P.ω :=
    ⟨A.length,A.ready.1.1.1,A.P.omega_lt A.ready.2.1,
      ZF.exists_inclusionInjection zf' _ (fun _ m => m)⟩
  obtain ⟨e,rfl,t,_,⟨V,v⟩,g,k⟩ := A.catalogue_setup i a p l
  obtain ⟨m,n⟩ := A.ranked_tests_in v.rank u
  obtain ⟨P⟩ := t.product
  obtain ⟨H,q⟩ := P.complete
  exact P.signed_of_listed ⟨V,v.rank,v.mem⟩ b q.1 (h A t v m n b k P q)

theorem derive_listed (h : ListedSelection) : Derives countableTheory (forceable noGoal) := by
  apply derive_countable (.inr (.zf .extensionality))
  intro N n count
  have z : N.Models ZFC := ⟨n.1,fun _ t => n.2 _ (.inr t)⟩
  obtain ⟨A⟩ := mixed_of_ready z (FirstOrderSemantics.sound_l n derive_ready) count
  refine (forceable_iff _ z.1).mpr ⟨A.D,A.V,witness_of_all z count (A.P.stable A.last).1.order
    ⟨A.P.b,(A.P.stable A.last).1.base⟩ ?_⟩
  intro U gen
  obtain ⟨e,m⟩ := A.P.ground A.last gen
  let B : Mixed N := { A with U := U, gen := gen, e := e, map := m }
  exact B.colors_goal (B.colors_of_listed h)

theorem via_listed (h : ListedSelection) (u : Consistent countableTheory) : Separation :=
  transfer_of_derivation (fun _ k => .inr k) (derive_listed h) u

end InfinitaryCombinatorics.Formalizations.CHBracket.Object.Joint
end

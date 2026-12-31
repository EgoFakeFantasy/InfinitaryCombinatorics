import Formalizations.CHBracket.AlternatingCardinal
import Formalizations.CHBracket.PreparedModels

/-!
# An actual mixed generic from syntactic consistency

Haoxuan Ye

The same inaccessible witnesses the local measures, indexes every
Sacks/collapse block and serves as the length of the iteration.
The generic is external to the enumerated model. Its quotient exists
without a transitive-model assumption.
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

structure Mixed (M : Structure.{1}) where
  count : Enumerated M
  length : M.Domain
  P : Run M length
  ready : Ready_d (pairing P.z) length
  D : M.Domain
  V : M.Domain
  last : P.Row length D V
  U : M.Domain → Prop
  gen : Generic_d M D V D U
  e : M.Domain → (P.ext D V U).Domain
  map : P.Ground D V U e

namespace Mixed
variable (A : Mixed M)

abbrev N := A.P.ext A.D A.V A.U

theorem extension : GenericExtension M A.N :=
  ⟨ZFC.models_zf_l A.P.z,A.D,A.V,A.U,(A.P.stable A.last).1.order,A.gen,rfl⟩

theorem reads : CountableSupport.Reads A.P.z A.P.ω A.length A.P.F A.P.G A.P.b A.D A.V A.U :=
  A.P.reads A.last A.ready.2.1.2.1
    (Relative.uncountable (ZFC.models_zf_l A.P.z) A.ready.1 A.P.hw) A.gen

theorem collapsed {a : A.N.Domain} (h : a ∈ A.e A.length) :
    A.N.CardinalLessOrEqual (pairing A.map.zfc) a (A.e A.P.X) :=
  A.P.small A.ready.2.1.2.1.isLimitOrdinal A.last A.gen A.map h

theorem fresh {a B R} (i : M.mem a A.length) (h : A.P.Row a B R)
    {j} (pre : PrefixMap A.P.z B R A.D A.V A.U j) :
    ∃ g, A.N.IsSetFunctionFromTo (pairing A.map.zfc) g (A.e A.P.ω) (A.e A.P.ω) ∧
      ∀ y, j y ≠ g :=
  A.P.fresh A.ready.2.1.2.1.isLimitOrdinal i h A.last A.gen A.map.zfc pre A.map.nat

end Mixed

theorem mixed_of_ready (z : M.Models ZFC) (a : M.SatisfiesSentence hasReady) (u : Enumerated M) :
    Nonempty (Mixed M) := by
  rw [at_env _ M.nonempty.some] at a
  obtain ⟨k,h⟩ := (hasReady_sat_l (pairing z) z.1 _).mp a
  obtain ⟨P⟩ := Alternating.build z h.2.1.2.1.1.1
  obtain ⟨D,V,last⟩ := P.last
  obtain ⟨f,onto⟩ := u
  obtain ⟨g,e,gen,r⟩ := P.generic last f onto
  exact ⟨⟨⟨f,onto⟩,k,P,h,D,V,last,g,gen,e,r⟩⟩

theorem consistent_mixed (h : Consistent strongTheory) :
    ∃ M : Structure.{1}, M.Models strongTheory ∧ M.Models preparedTheory ∧ Nonempty (Mixed M) := by
  obtain ⟨N,n,u⟩ := ground (.inr (.zf .extensionality)) h
  have z : N.Models ZFC := ⟨n.1,fun _ k => n.2 _ (.inr k)⟩
  have r := FirstOrderSemantics.sound_l n strong_preparation
  exact ⟨N,n,insert_model z r,mixed_of_ready z r u⟩

theorem countable_mixed (h : Consistent countableTheory) :
    ∃ M : Structure.{1}, M.Models countableTheory ∧ Nonempty (Mixed M) := by
  obtain ⟨N,n,u⟩ := ground (.inr (.zf .extensionality)) h
  have z : N.Models ZFC := ⟨n.1,fun _ k => n.2 _ (.inr k)⟩
  exact ⟨N,n,mixed_of_ready z (FirstOrderSemantics.sound_l n derive_ready) u⟩

theorem via_mixed (proof : ∀ {M : Structure.{1}} (A : Mixed M), A.N.SatisfiesSentence noGoal)
    (h : Consistent countableTheory) : Separation := by
  obtain ⟨_,_,⟨A⟩⟩ := countable_mixed h
  obtain ⟨_,y,_⟩ := positive_model_exists
  exact separation y (negative_iff.mpr ⟨A.map.zfc,proof A⟩)

end InfinitaryCombinatorics.Formalizations.CHBracket.Object.Joint
end

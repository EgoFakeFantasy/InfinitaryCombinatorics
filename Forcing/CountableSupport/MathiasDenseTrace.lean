import TraceReflection
import DenseDiagonal
import MathiasCompatibility

/-! The generic reservoir meets a dense family of infinite subsets. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace Mathias
variable {ω top w z₀ o e N θ U Q O I z d l h g c κ A L B S D V T X Y R E J F K H G i j k m n a b s x y p q r u v f t P W γ δ α : M.Domain}

open Characteristics.Cone

variable (M : Structure.{u}) in
set_predicate FromSection_d / fromSection_m (L p) in M :=
  ⟪∃ s a, kpair_sat_l(p,s,a) ∧ a ∈ L⟫

/-- Refine a condition without changing its stem, choosing its new
reservoir from the specified dense section. -/
theoremₛ meet_section (pos : Poset_d pairs w A T top)
    {U₀ : M.Domain → Prop} (gen : Generic_d M A T A U₀)
    (refineL : ∀ X, InfiniteReal_d M w X →
      ∃ Y, M.mem Y L ∧ InfiniteReal_d M w Y ∧ M.MemberSubset Y X) :
    ∃ q, U₀ q ∧ FromSection_d M L q := by
  let ρ := (Definable.nilEnv L).push L
  let φ : UnarySchema 1 := {code := closedₛ fromSection_m (.bound 1) .newest}
  have read q : φ.denote ρ q ↔ FromSection_d M L q :=
    readₛ fromSection_sat_l M Z.1 (ρ.push q) (.bound 1) .newest
  suffices ∃ q, U₀ q ∧ φ.denote ρ q by
    obtain_dep ⟨q,hq,ok⟩ := this
    exact ⟨q,hq,(read q).mp ok⟩
  apply meet Z gen φ ρ
  intro p hp
  obtain_dep ⟨s,a,ps,pool⟩ := (pos.1 p).mp hp
  obtain_dep ⟨b,hb,big,ba⟩ := refineL a ⟨pool.2.1,pool.2.2.2.1⟩
  obtain_dep ⟨q,qs⟩ := (pairs).total s b
  obtain ⟨hq,qp⟩ := tail_le Z pos hp ps qs ba big.2
  exact ⟨q,hq,qp,(read q).mpr ⟨s,b,qs,hb⟩⟩

include Z in
/-- Use exact inclusion for the relation supplied to reflection.
The final Mathias real will only be almost contained. -/
theoremₛ refinements (w : M.Domain) :
    ∃ Q, ∀ X Y, M.MemberSubset X w →
      (Entry_d M X Y Q ↔ InfiniteReal_d M w Y ∧ M.MemberSubset Y X) := by
  obtainₛ P,power := ⟪𝒫(w)⟫
  obtainₛ Q,graph,edge := ⟪X,Y ∈ P | infiniteReal_sat_l(w,Y) ∧ Y ⊆ X⟫ using pairs
  refine ⟨Q,?_⟩
  intro X Y sub
  exact (edge X Y).trans ⟨fun h => h.2.2,fun h =>
    ⟨(power X).mpr sub,(power Y).mpr h.1.1,h⟩⟩

end Mathias

end InfinitaryCombinatorics.CountableSupport

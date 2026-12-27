import MorassTwoDirectWidth
import MorassTwoPrepare

/-! # Projected diagrams with a direct end

A specified ordinary gap-one morass is the projection, including its
last row. The lower terminal width is θ itself. The end is also given
over every other extension of the induced horizontal table. The latter
clause is useful when a large family of paths is separately available.
-/

noncomputable section
namespace InfinitaryCombinatorics.Jensen.MorassTwo
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Ideal
open Thinning InfinitaryCombinatorics.Jensen.System Width
open InfinitaryCombinatorics.Jensen.Square
open InfinitaryCombinatorics.Jensen.Fine (Same_d)
open InfinitaryCombinatorics.Jensen.Morass

universe u
variable {M : Structure.{u}}
variable {ω κ θ α β γ δ ξ η ζ ι τ σ μ ν a b c d e f g h i j k l m n o p q r s t u v w x y z
  A B C D E F G H I J K L N P Q R S T U V W X Y Z' a' b' c' d' e' f' g' h' i' j' k' x' y' z' : M.Domain}
variable {Z : M.Models ZF}


theoremₛ Routed_d.projection (h : Routed_d (pairs Z) κ V P D U) (ok : M.IsOrdinal κ) :
    Projection Z D κ U V κ :=
  ⟨⟨ok,h.1.1⟩,ok,h.1.2.2.1,h.1.2.2.2.2.1.1,h.2.1⟩

theoremₛ Routed_d.top (h : Routed_d (pairs Z) κ V P D U) (lim : M.IsLimitOrdinal κ)
    (gk : M.SuccessorOf G κ) (st : Diagram_d V G) (c : Cell_d V κ θ A) :
    AtTop Z κ θ D U V G :=
  ⟨⟨h.projection lim.1,lim,⟨KP.successor_isOrdinal (ZF.modelsKP Z) lim.1 gk,st⟩,
    gk.predecessor_mem,_,c⟩,h.1.2.1,h.1.2.2.2.2.2⟩

theoremₛ proper_part (base : Base Z ω κ) (m : Simplified_d (pairs Z) κ θ V) :
    Stage Z V κ ∧ NarrowLevels_d V κ κ := by
  obtain ⟨⟨_,s,d⟩,n,_⟩ := m
  have sub := (KP.successor_isOrdinal (ZF.modelsKP Z) base.ord s).transitive _ s.predecessor_mem
  exact ⟨⟨base.ord,⟨⟨fun _ z => d.1.1 _ (sub _ z),fun _ z => d.1.2 _ (sub _ z)⟩,
    fun _ z => d.2 _ (sub _ z)⟩⟩,fun _ z _ _ c => (n _ z _ _ c).1⟩

section
variable (I : kpair_convention_l.Interpretation M)

set_predicate FreeRoute_d / morassTwoFreeRoute_m (κ V R P D U) in M using I :=
  ⟪ZeroPlan_d(κ,V,R,P) ∧ Routed_d(κ,V,P,D,U) ∧ GoodEntrances_d(D,U,κ)⟫

set_predicate DirectSystem_d / morassTwoDirectSystem_m (κ θ V R P D U J G X E A F T) in M using I :=
  ⟪FreeRoute_d(κ,V,R,P,D,U) ∧ Formula.satisfies_isSuccessor_iff(J,θ) ∧
    Formula.satisfies_isSuccessor_iff(G,κ) ∧ OpenProjection_d(κ,θ,D,U,V,G) ∧
    ResetLift_d(D,U,V,κ,θ,J,G,X,E,A,F,T) ∧ System_d(κ,θ,θ,F,T) ∧
    ∀ Y, Diagram_d(Y,J) → Copies_d(θ,E,Y) →
      ∃ S, ProjectedEnd_d(Y,U,V,A,κ,θ,J,G,S) ∧ Upper_d(κ,θ,Y,S)⟫

set_predicate DirectSystems_d / morassTwoDirectSystems_m (κ θ V) in M using I :=
  ⟪∀ R, ∃ P D U J G X E A F T, DirectSystem_d(κ,θ,V,R,P,D,U,J,G,X,E,A,F,T)⟫

set_predicate FreeRouteLaw_d / morassTwoFreeRouteLaw_m () in M using I :=
  ⟪∀ ω κ V, Formula.satisfies_isOmega_iff(ω) → ω ∈ κ →
    Formula.satisfies_isRegularCardinal_iff(κ) → Diagram_d(V,κ) → NarrowLevels_d(V,κ,κ) →
    ResetsThrough_d(V,κ) → ∀ R, ∃ P D U, FreeRoute_d(κ,V,R,P,D,U)⟫

set_predicate DirectSystemLaw_d / morassTwoDirectSystemLaw_m () in M using I :=
  ⟪∀ ω κ θ V, Formula.satisfies_isOmega_iff(ω) → ω ∈ κ →
    Formula.satisfies_isRegularCardinal_iff(κ) → hartogs_sat_l(θ,κ) →
    Simplified_d(κ,θ,V) → ResetsThrough_d(V,κ) → DirectSystems_d(κ,θ,V)⟫

set_predicate DirectConstruction_d / morassTwoDirectConstruction_m () in M using I :=
  ⟪∀ ω κ θ, Formula.satisfies_isOmega_iff(ω) → ω ∈ κ →
    Formula.satisfies_isRegularCardinal_iff(κ) → hartogs_sat_l(θ,κ) →
    ∃ V, Simplified_d(κ,θ,V) ∧ Pattern_d(V,κ) ∧ DirectSystems_d(κ,θ,V)⟫

end

def freeRouteLaw : Sentence := ⟨morassTwoFreeRouteLaw_m,morassTwoFreeRouteLaw_m_freeClosed⟩

def directSystemLaw : Sentence :=
  ⟨morassTwoDirectSystemLaw_m,morassTwoDirectSystemLaw_m_freeClosed⟩

def directConstruction : Sentence :=
  ⟨morassTwoDirectConstruction_m,morassTwoDirectConstruction_m_freeClosed⟩

theoremₛ directConstruction_iff (Z : M.Models ZF) :
    M.SatisfiesSentence directConstruction ↔ ∀ ω κ θ, M.IsOmega ω → M.mem ω κ →
      M.IsRegularCardinal (pairs Z) κ → M.IsHartogsNumber (pairs Z) θ κ →
      ∃ V, Simplified_d (pairs Z) κ θ V ∧ Pattern_d V κ ∧ DirectSystems_d (pairs Z) κ θ V := by
  rw [Structure.satisfiesSentence_iff]
  have step f := morassTwoDirectConstruction_sat_l (pairs Z) Z.1 (⟨Fin.elim0,f⟩ : Env M 0)
  exact ⟨fun h => (step fun _ => Classical.choice M.nonempty).mp (h _),fun h f => (step f).mpr h⟩

end InfinitaryCombinatorics.Jensen.MorassTwo

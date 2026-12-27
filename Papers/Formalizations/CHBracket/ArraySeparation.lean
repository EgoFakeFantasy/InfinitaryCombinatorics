import Formalizations.CHBracket.ArrayNodes

/-!
# Compatible tree conditions lie on comparable histories

The first *time* at which histories disagree witnesses disjointness.
This order is distinct from the order of the forcing coordinates used
to synchronize the array.

Haoxuan Ye
-/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
open Set Filter Cardinal
open scoped Classical
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
open YesMetaZFC.SetTheory.InnerModel
open Axiomatization Axiomatization.Inside
namespace Relative

namespace Alternating
open InfinitaryCombinatorics.CountableSupport
open YesMetaZFC.Model.Forcing.Internal
variable {S : Structure.{1}} (Z : S.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)
local_alias "pairs" => kpair_interpretation_l S (And.left Z) (KP.exists_pair (ZF.modelsKP zf))

namespace Cuts
variable {w κ : S.Domain}
variable {J i j p q a b c x y : S.Domain}
open Blend
variable {k B R L F D V X Y r s t u v z a' b' p' q' u' x' y' : S.Domain}
variable {M N O E H G A T W U Z₀ m n e f g h₀ l i' j' m' n' s' t' r' v' z' : S.Domain}
open Palette
open Grading
variable {π : Filtration S} {P : Run S π.k} {Δ : Grading π P F E M N}
variable {α β γ δ θ η Y₀ X₀ K H₀ Q₀ D₀ V₀ L₀ U₀ G₀ J₀ n₀ p₀ q₀ r₀ i₀ j₀ : S.Domain}
open ReadingRows
variable {C P₀ P₁ D₁ T₁ H₁ L₁ H₂ V₁ Y₁ F₁ Z₁ c₀ d₀ a₀ b₀ x₀ y₀ t₀ u₀ l₀ : S.Domain}
variable {g₀ : Grades π w}
variable {I₀ P₂ p₂ r₂ a₂ b₂ c₂ j₂ X₂ m₂ x₂ y₂ z₂ : S.Domain}

namespace Arrays
variable {τ : TailSystem π}
open Independent
variable {d Q : S.Domain}

theorem earliest (Z : S.Models ZFC) (on' : S.IsOrdinal n)
    (b : ∃ j, S.mem j n ∧ ¬ (S.mem j x ↔ S.mem j y)) :
    ∃ j z, S.mem j n ∧ Trunc_d (S := S) j x z ∧ Trunc_d (S := S) j y z ∧
      ¬ (S.mem j x ↔ S.mem j y) := by
  have zf' := ZFC.models_zf_l Z
  have kp' := ZF.modelsKP zf'
  obtainₛ A,t := ⟪r ∈ n | ¬ (r ∈ x ↔ r ∈ y)⟫
  obtain ⟨i,m,h⟩ := b
  obtain ⟨j,e,l⟩ := on'.wellOrder.least A (fun _ a => ((t _).mp a).1) ⟨i,(t _).mpr ⟨m,h⟩⟩
  obtain ⟨jn,u⟩ := (t _).mp e
  obtain ⟨z,a⟩ := truncate Z j x
  refine ⟨j,z,jn,a,?_,u⟩
  intro r
  by_cases rj : S.mem r j
  · have g : S.mem r x ↔ S.mem r y := by
      by_contra bad
      rcases l _ ((t _).mpr ⟨on'.transitive _ jn _ rj,bad⟩) with eq|jr
      · exact KP.mem_irrefl_d kp' _ ((eq _).mp rj)
      exact KP.mem_irrefl_d kp' _ ((on'.mem jn).transitive _ rj _ jr)
    exact (trunc_on a rj).trans (g.trans (and_iff_left rj).symm)
  exact (a _).trans (iff_of_false (fun h => rj h.2) (fun h => rj h.2))

namespace ReadingTree
variable (v₀ : ReadingTree τ g₀ H p K T)
include v₀

theorem comparable (a : Node_d (S := S) T n x q) (b : Node_d (S := S) T m y r)
    (nm : n = m ∨ S.mem n m) (hs : π.Has s) (sq : π.Le s q) (sr : π.Le s r) :
    Trunc_d (S := S) n y x := by
  have on' := v₀.ordinal.mem (v₀.point a).1
  by_cases diff : ∃ i, S.mem i n ∧ ¬ (S.mem i x ↔ S.mem i y)
  · obtain ⟨j,z,jn,t,l,ne⟩ := earliest π.z on' diff
    have jw := v₀.ordinal.transitive _ (v₀.point a).1 _ jn
    have jm : S.mem j m := by
      rcases nm with rfl|v
      · exact jn
      exact (v₀.ordinal.mem (v₀.point b).1).transitive _ v _ jn
    obtain ⟨p',c⟩ := v₀.node jw (trunc_sub t)
    obtain ⟨i,ei,e⟩ := v₀.schedule.1.2.1 _ jw
    obtain ⟨u,v,f⟩ := g₀.fork ei (v₀.condition c)
    obtain ⟨hu,hv,d,_⟩ := g₀.fork_spec ei f
    have m₀ := v₀.side c a jn t e f
    have n₀ := v₀.side c b jm l e f
    have h := d.2.2.1 _ hs
    apply False.elim
    apply ne
    constructor
    · intro p₀
      by_contra o
      exact h (π.trans hs (v₀.condition b) hu sr (n₀.2 o))
        (π.trans hs (v₀.condition a) hv sq (m₀.1 p₀))
    intro p₀
    by_contra o
    exact h (π.trans hs (v₀.condition a) hu sq (m₀.2 o))
      (π.trans hs (v₀.condition b) hv sr (n₀.1 p₀))
  intro j
  have v := (v₀.point a).2.1
  refine ⟨fun h => ⟨?_,v _ h⟩,fun h => ?_⟩
  · exact by_contra fun o => diff ⟨j,v _ h,fun t => o (t.mp h)⟩
  exact by_contra fun o => diff ⟨j,h.2,fun t => o (t.mpr h.1)⟩

end ReadingTree
end Arrays
end Cuts
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end

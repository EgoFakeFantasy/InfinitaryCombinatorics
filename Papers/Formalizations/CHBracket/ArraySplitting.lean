import Formalizations.CHBracket.ArrayBackward
import Formalizations.CHBracket.ArrayNodes

/-!
# Trees to which quotient fusion applies

The children of a node need only lie below the two ordered sides of
a common fork. This permits skipping levels and passing to smaller
rectangles. The common fork need not be the fork of the node itself.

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

set_predicate Split_d / arraySplit_m (k B R L M i q r) in S :=
  ⟪∃ s u v, bifurcateRows_sat_l(k,B,R,L,M,i,s,u,v) ∧
    rd_entry0_sat_l(q,u,R) ∧ rd_entry0_sat_l(r,v,R)⟫

abbrev Split (g₀ : Grades π w) (i q r) :=
  Split_d (S := S) π.k π.B π.R π.L g₀.M i q r

structure SplittingTree (τ : TailSystem π) (g₀ : Grades π w) (K T : S.Domain) : Prop where
  omega : S.IsOmega w
  schedule : Schedule τ g₀ w K
  point : ∀ {n x q}, Node_d (S := S) T n x q → S.mem n w ∧ S.MemberSubset x n ∧ S.mem q τ.Q
  node : ∀ {n x}, S.mem n w → S.MemberSubset x n → ∃ q, Node_d (S := S) T n x q
  only : ∀ {n x q r}, Node_d (S := S) T n x q → Node_d (S := S) T n x r → q = r
  lower : ∀ {n x q m y r}, Node_d (S := S) T n x q → Node_d (S := S) T m y r →
    (n = m ∨ S.mem n m) → Trunc_d (S := S) n y x → π.Le r q
  aligned : ∀ {n x q y r i s}, Node_d (S := S) T n x q → Node_d (S := S) T n y r →
    S.mem i π.k → Agree_d (S := S) K i x y → π.Cut i q s → π.Cut i r s
  ordered : ∀ {n m i x y q r}, S.SuccessorOf m n → Rd_entry_d n i K →
    Node_d (S := S) T m x q → Node_d (S := S) T m y r →
    Trunc_d (S := S) n y x → S.mem n y → Split g₀ i q r
  repeats : ∀ {n i}, Rd_entry_d n i K → Returns_d (S := S) w K i
  changes : ∀ {n x q i}, Node_d (S := S) T n x q → g₀.Active i →
    ¬ S.mem i τ.α → π.Change q i → Returns_d (S := S) w K i

theorem ReadingTree.splitting (h : ReadingTree τ g₀ H p K T) : SplittingTree τ g₀ K T := by
  refine ⟨h.omega,h.schedule,h.point,h.node,h.only,h.lower,h.aligned,?_,h.repeats,h.changes⟩
  intro n m i x y q r sc e b c t ny
  have nw := (coords π.z h.schedule.1 e).1
  obtain ⟨s,a⟩ := h.node nw (trunc_sub t)
  obtain ⟨u,v,f⟩ := g₀.fork (h.active e) (h.condition a)
  exact ⟨s,u,v,f,(h.side a b sc.predecessor_mem (trunc_id (trunc_sub t)) e f).2
    (no_bit π.z (trunc_sub t)),(h.side a c sc.predecessor_mem t e f).1 ny⟩

namespace SplittingTree
variable (v₀ : SplittingTree τ g₀ K T)
include v₀

theorem ordinal : S.IsOrdinal w := v₀.omega.isOrdinal (ZF.modelsKP (ZFC.models_zf_l π.z))

theorem active (e : Rd_entry_d n i K) : g₀.Active i := (coords π.z v₀.schedule.1 e).2

theorem condition (e : Node_d (S := S) T n x q) : π.Has q := τ.has (v₀.point e).2.2

theorem pred (a : S.mem l w) (v : n = l ∨ S.mem n l) : S.mem n w := by
  rcases v with rfl|h
  · exact a
  exact v₀.ordinal.transitive _ a _ h

theorem sub (a : S.mem l w) (v : n = l ∨ S.mem n l) : S.MemberSubset n l := by
  rcases v with rfl|h
  · exact fun _ b => b
  exact (v₀.ordinal.mem a).transitive.memberSubset h

theorem after (a : S.mem l w) (nl : S.mem n l) (b : S.mem m w) (sc : S.SuccessorOf m n) :
    m = l ∨ S.mem m l := next_below π.z v₀.ordinal a b nl sc

end SplittingTree
end Arrays
end Cuts
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end

import Formalizations.CHBracket.ArrayTickets
import Formalizations.CHBracket.ArrayLayers

/-!
# Choosing a tail coordinate from an earlier layer

A valid history requests the indicated entry in the book of countable
supports, provided the coordinate is active and in the tail. An invalid
history asks to repeat a previous bit position or the first coordinate.
This also forces every coordinate ever used to recur.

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

set_predicate Demand_d / arrayDemand_m (α E U F x k i) in S :=
  ⟪i ∈ E ∧ ¬ i ∈ α ∧ ∃ p f, rd_entry0_sat_l(x,p,F) ∧ rd_entry0_sat_l(p,f,U) ∧
    rd_entry0_sat_l(k,i,f)⟫

set_predicate Duty_d / arrayDuty_m (α E U n J F x k i) in S :=
  ⟪(∀ j, Demand_d(α,E,U,F,x,k,j) → Formula.satisfies_extensionalEq_iff_eq(j,i)) ∧
    (¬ x ⊆ n → ((¬ k ∈ n → Formula.satisfies_extensionalEq_iff_eq(i,α)) ∧
      ∀ j, rd_entry0_sat_l(k,j,J) → Formula.satisfies_extensionalEq_iff_eq(j,i)))⟫

set_predicate Work_d / arrayWork_m (α E U D n J F t i) in S :=
  ⟪∀ x k, arrayTicket_sat_l(D,n,x,k,t) → Duty_d(α,E,U,n,J,F,x,k,i)⟫

set_predicate Route_d / arrayRoute_m (α E U D n J F m K) in S :=
  ⟪∀ t ∈ m, n ∈ t → ∀ i, rd_entry0_sat_l(t,i,K) → Work_d(α,E,U,D,n,J,F,t,i)⟫

abbrev Duty (τ : TailSystem π) (g₀ : Grades π w) (U n J F x k i) :=
  Duty_d (S := S) τ.α g₀.E U n J F x k i

abbrev Work (τ : TailSystem π) (g₀ : Grades π w) (U D n J F t i) :=
  Work_d (S := S) τ.α g₀.E U D n J F t i

abbrev Route (τ : TailSystem π) (g₀ : Grades π w) (U D n J F m K) :=
  Route_d (S := S) τ.α g₀.E U D n J F m K

theorem fulfill (ea : g₀.Active τ.α) (book : π.Book w U)
    (v : Layer τ g₀ H n J F) (x k : S.Domain) :
    ∃ i, g₀.Active i ∧ ¬ S.mem i τ.α ∧ Duty τ g₀ U n J F x k i := by
  have irr := KP.mem_irrefl_d (ZF.modelsKP (ZFC.models_zf_l π.z)) τ.α
  obtain ⟨s,_,X,pw,h⟩ := v
  by_cases b : ∃ i, Demand_d (S := S) τ.α g₀.E U F x k i
  · obtain ⟨i,ei,ai,p,f,l,c,g⟩ := b
    refine ⟨i,ei,ai,?_,fun no => (no ((pw _).mp (site h l))).elim⟩
    rintro j ⟨_,_,_,_,l',c',g'⟩
    obtain rfl := fixed π.z h.1 l l'
    obtain rfl := book.unique _ _ _ c c'
    exact fixed π.z (book.lists _ _ c).1 g' g
  by_cases a : S.mem k n
  · obtain ⟨i,m,e⟩ := s.1.2.1 _ a
    exact ⟨i,m,s.2 _ _ e,fun _ d => (b ⟨_,d⟩).elim,fun _ =>
      ⟨fun u => (u a).elim,fun _ l => fixed π.z s.1 l e⟩⟩
  exact ⟨_,ea,irr,fun _ d => (b ⟨_,d⟩).elim,fun _ =>
    ⟨fun _ => rfl,fun _ l => (a (coords π.z s.1 l).1).elim⟩⟩

theorem route_extend (s : Schedule τ g₀ m K)
    (a : Append_d (S := S) m i K O)
    (h : Route τ g₀ U D n J F m K)
    (job : S.mem n m → Work τ g₀ U D n J F m i) :
    Route τ g₀ U D n J F l O := by
  intro t tl nt j e
  rcases (a _ _).mp e with b|⟨rfl,rfl⟩
  · exact h _ (coords π.z s.1 b).1 nt _ b
  exact job nt

end Arrays
end Cuts
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end

import MorassTwoTransportLift
import MorassTwoFiniteEntrances
import MorassStraightThread

/-! # Requests not yet realized by an entrance

Keep the requested set X fixed. A proper step retains the old gaps
and fills the least remaining request. Minimality is internal to
the model and does not presuppose an external enumeration of X.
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

variable {D' U' V' L' R' E' F' A' B' C' T' W' : M.Domain}

set_predicate Pending_d / morassTwoPending_m (X s q) in M :=
  ⟪q ∈ X ∧ ¬ ArrowGap_d(s,q)⟫

set_predicate NextGap_d / morassTwoNextGap_m (X s q) in M :=
  ⟪Pending_d(X,s,q) ∧ ∀ x ∈ q, ¬ Pending_d(X,s,x)⟫

set_predicate Within_d / morassTwoWithin_m (X s) in M :=
  ⟪∀ x, ArrowGap_d(s,x) → x ∈ X⟫

set_predicate Gains_d / morassTwoGains_m (X s t) in M :=
  ⟪(∀ x, ArrowGap_d(s,x) → ArrowGap_d(t,x)) ∧ ∀ q, NextGap_d(X,s,q) → ArrowGap_d(t,q)⟫

theoremₛ next_gap (Z : M.Models ZF) (h : ∃ x, Pending_d X s x) : ∃ q, NextGap_d X s q := by
  obtainₛ P, read := ⟪x ∈ X | ¬ ArrowGap_d(s,x)⟫
  obtain ⟨_,e⟩ := h
  obtain ⟨q,m,min⟩ := KP.mem_minimal_exists_d (ZF.modelsKP Z) ⟨_,(read _).mpr e⟩
  exact ⟨q,(read _).mp m,fun _ l d => min _ ((read _).mpr d) l⟩

theoremₛ Within_d.pending (r : Within_d X s) (h : ¬ ExactCuts_d X s) :
    ∃ x, Pending_d X s x := by
  apply Classical.byContradiction
  intro n
  exact h fun x => ⟨r x,fun a => Classical.byContradiction fun b => n ⟨x,a,b⟩⟩

theoremₛ NextGap_d.unique (h : NextGap_d X s q) (r : NextGap_d X s x)
    (Z : M.Models ZF) (o : M.IsOrdinal w) (qw : M.mem q w) (xw : M.mem x w) : q = x := by
  rcases o.compare_eq_l Z.1 qw xw with e|l|l
  · exact e
  · exact (r.2 _ l h.1).elim
  exact (h.2 _ l r.1).elim

theoremₛ Gains_d.back (gain : Gains_d X s t) (e : Pending_d X t x) : Pending_d X s x :=
  ⟨e.1,fun g => e.2 (gain.1 _ g)⟩

theoremₛ Gains_d.strict (gain : Gains_d X s t) (h : NextGap_d X s q)
    (e : Pending_d X t x) (Z : M.Models ZF) (o : M.IsOrdinal w)
    (qw : M.mem q w) (xw : M.mem x w) : M.mem q x := by
  rcases o.compare_eq_l Z.1 qw xw with rfl|l|l
  · exact (e.2 (gain.2 _ h)).elim
  · exact l
  exact (h.2 _ l (gain.back e)).elim

theoremₛ Gains_d.then_gain (gain : Gains_d X s t) (h : ∀ x, ArrowGap_d t x → ArrowGap_d r x) :
    Gains_d X s r :=
  ⟨fun _ g => h _ (gain.1 _ g),fun _ q => h _ (gain.2 _ q)⟩

theoremₛ Pushed_d.within (push : Pushed_d s t q u) (r : Within_d X s) (qx : M.mem q X) :
    Within_d X t := by
  intro x h
  rcases (push.2.2.2 x).mp h with g|rfl
  · exact r _ g
  exact qx

end InfinitaryCombinatorics.Jensen.MorassTwo

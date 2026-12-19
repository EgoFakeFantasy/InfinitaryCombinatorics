import MorassComparisonRays

/-! # The order type of the prescribed paths

Separation selects the exact family of paths through the prescribed
positions. Comparison of a pair of labels, even in a single chart,
separates their paths. The graph sending each label to its path is a
bijection in the original model.
-/

noncomputable section
namespace InfinitaryCombinatorics.Jensen.Morass
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Ideal
open Thinning InfinitaryCombinatorics.Jensen.System Width
open InfinitaryCombinatorics.Jensen.Square InfinitaryCombinatorics.Jensen.Fine

universe u
variable {M : Structure.{u}}
variable {ω κ θ α β γ δ ξ η ζ ι τ σ μ ν a b c d e f g h i j k l m n o p q r s t u v w x y z
  A B C D E F G H I J K L N P Q R S T U V W X Y Z' a' b' c' d' e' f' g' h' i' j' k' x' y' z' : M.Domain}
variable {Z : M.Models ZF}

set_predicate Threads_d / threadsMorass_m (G D h S u Q) in M :=
  ⟪∀ p, p ∈ Q ↔ ∃ y ∈ u, Thread_d(G,D,h,S,y,p)⟫

theoremₛ threads_ex (Z : M.Models ZF) (G D h S u : M.Domain) :
    ∃ Q, Threads_d G D h S u Q := by
  obtain ⟨W,paths⟩ := path_set Z D h
  obtainₛ Q,read := ⟪p ∈ W | ∃ y ∈ u, Thread_d(G,D,h,S,y,p)⟫
  refine ⟨Q,fun p => (read p).trans ⟨And.right,fun a => ⟨?_,a⟩⟩⟩
  obtain ⟨_,_,b⟩ := a
  exact (paths p).mpr b.1

structure ThreadLine (Z : M.Models ZF) (G D h S u Q : M.Domain) : Prop extends Stage Z D h where
  prep : Prepared_d G D h S
  nodes : NodeLine_d G h u
  threads : Threads_d G D h S u Q

namespace ThreadLine
variable (line : ThreadLine Z G D h S u Q)
include line

theoremₛ read (mp : M.mem p Q) : ∃ y, M.mem y u ∧ Thread_d G D h S y p :=
  (line.threads _).mp mp

theoremₛ path (mp : M.mem p Q) : Path_d D h p := by
  obtain ⟨_,_,r⟩ := line.read mp
  exact r.1

theoremₛ get (yu : M.mem y u) : ∃ p, M.mem p Q ∧ Thread_d G D h S y p := by
  obtain ⟨p,r⟩ := line.prep.thread line.toStage (line.nodes.2.2 _ yu).1
  exact ⟨p,(line.threads p).mpr ⟨y,yu,r⟩,r⟩

theoremₛ unique (yu : M.mem y u)
    (p₀ : Thread_d G D h S y p) (q₀ : Thread_d G D h S y q) : p = q :=
  line.prep.unique line.toStage (line.nodes.2.2 _ yu).1 p₀ q₀

theoremₛ lt (yu : M.mem y u) (ty : M.mem t y)
    (p₀ : Thread_d G D h S t p) (q₀ : Thread_d G D h S y q) : Below_d D p q :=
  line.prep.below line.toStage (line.nodes.2.2 _ yu).1 p₀ q₀ ((line.nodes.2.2 _ yu).2 _ ty)

theoremₛ inj (tu : M.mem t u) (yu : M.mem y u)
    (p₀ : Thread_d G D h S t p) (p₁ : Thread_d G D h S y p) : t = y := by
  rcases line.nodes.1.compare_eq_l Z.1 tu yu with eq|ty|yt
  · exact eq
  · exact (p₀.1.ne (line.lt yu ty p₀ p₁) Z rfl).elim
  exact (p₀.1.ne (line.lt tu yt p₁ p₀) Z rfl).elim

theoremₛ chain : Chain_d D h Q := by
  obtain ⟨y,yu⟩ := line.nodes.2.1
  obtain ⟨p,mp,_⟩ := line.get yu
  refine ⟨⟨p,mp⟩,fun _ m => line.path m,?_⟩
  intro q mq r mr
  obtain ⟨v,vu,a⟩ := line.read mq
  obtain ⟨w,wu,b⟩ := line.read mr
  rcases line.nodes.1.compare_eq_l Z.1 vu wu with rfl|l|l
  · exact .inl (line.unique vu a b)
  · exact .inr (.inl (line.lt wu l a b))
  exact .inr (.inr (line.lt vu l b a))

theoremₛ ordered : OrderedMarks_d D Q := by
  intro A sub ne
  obtainₛ V,read := ⟪y ∈ u | ∃ p ∈ A, Thread_d(G,D,h,S,y,p)⟫
  obtain ⟨p,pa⟩ := ne
  obtain ⟨y,yu,r⟩ := line.read (sub _ pa)
  obtain ⟨t,tv,m⟩ := KP.mem_minimal_exists_d (ZF.modelsKP Z)
    ⟨y,(read y).mpr ⟨yu,p,pa,r⟩⟩
  obtain ⟨tu,q,qa,s⟩ := (read t).mp tv
  refine ⟨q,qa,?_⟩
  intro b ba
  obtain ⟨x,xu,d⟩ := line.read (sub _ ba)
  rcases line.nodes.1.compare_eq_l Z.1 tu xu with rfl|l|l
  · exact .inl (line.unique tu s d)
  · exact .inr (line.lt xu l s d)
  exact (m x ((read x).mpr ⟨xu,b,ba,d⟩) l).elim

theoremₛ bijection : M.Equinumerous (pairs Z) u Q := by
  let I := pairs Z
  obtainₛ F,fn,read := ⟪y ∈ u ↦ p ∈ Q | Thread_d(G,D,h,S,y,p)⟫ using I
  case total =>
    intro y yu
    obtain ⟨p,_,a⟩ := line.get yu
    exact ⟨p,a⟩
  case unique =>
    intro y yu p q a b
    exact line.unique yu a b
  case bound =>
    intro y p yu a
    exact (line.threads p).mpr ⟨y,yu,a⟩
  refine ⟨F,⟨fn,?_⟩,?_⟩
  · intro x y p a b
    obtain ⟨xu,s⟩ := (read _ _).mp a
    obtain ⟨yu,t⟩ := (read _ _).mp b
    exact line.inj xu yu s t
  intro p mp
  obtain ⟨y,yu,a⟩ := line.read mp
  exact ⟨y,yu,(read _ _).mpr ⟨yu,a⟩⟩

end ThreadLine

end InfinitaryCombinatorics.Jensen.Morass

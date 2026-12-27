import MorassTwoForestLaw
import MorassOrdinalRank
import MorassHullMaps

/-! # Initial sections of an ordinal along an injection

Pull back each initial segment by the same injection into κ. Collapse the subset of
the ordinal, retaining its elements as common names for all comparisons.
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

variable {Γ Λ Δ Ω χ ρ π Q' P' H' N' S' X' Y' : M.Domain}

set_predicate RankSlice_d / morassTwoRankSlice_m (δ r i X a f) in M :=
  ⟪(∀ x, x ∈ X ↔ x ∈ δ ∧ ∃ y ∈ i, rd_entry0_sat_l(x,y,r)) ∧
    Formula.satisfies_isOrdinal_iff(a) ∧ Transitions.iso_sat(X,a,f)⟫

namespace RankSlice_d

theoremₛ make (Z : M.Models ZF) (od : M.IsOrdinal δ) (r i : M.Domain) :
    ∃ X a f, RankSlice_d δ r i X a f := by
  obtainₛ X, cut := ⟪x ∈ δ | ∃ y ∈ i, rd_entry0_sat_l(x,y,r)⟫
  obtain ⟨_,_,o,c⟩ := number_subset Z od (X := X) (fun _ m => ((cut _).mp m).1)
  exact ⟨X,_,_,cut,o,c⟩

theoremₛ unique (p : RankSlice_d δ r i X a f) (Z : M.Models ZF) (q : RankSlice_d δ r i Y b g) :
    X = Y ∧ a = b ∧ f = g := by
  have eq := Z.1.eq_of_same_members _ _ fun z => (p.1 z).trans (q.1 z).symm
  subst Y
  exact ⟨rfl,mc_map_unique_l (ZF.models_kpi_l Z) p.2.2.toMc_map_d q.2.2.toMc_map_d
    p.2.1.transitive q.2.1.transitive⟩

theoremₛ sub (p : RankSlice_d δ r i X a f) (q : RankSlice_d δ r j Y b g)
    (oj : M.IsOrdinal j) (ij : M.mem i j) : M.MemberSubset X Y := by
  intro x m
  obtain ⟨xd,y,yi,e⟩ := (p.1 _).mp m
  exact (q.1 _).mpr ⟨xd,y,oj.transitive _ ij _ yi,e⟩

theoremₛ narrow (p : RankSlice_d δ r i X a f) (base : Base Z ω κ)
    (rr : Fn0_d δ κ r) (inj : ∀ x y z, Rd_entry_d x z r → Rd_entry_d y z r → x = y)
    (ik : M.mem i κ) : M.mem a κ := by
  let I := pairs Z
  obtainₛ (point) g, fn, graph := ⟪x ∈ X ↦ y ∈ i | rd_entry0_sat_l(x,y,r)⟫ using I
  case value =>
    intro x m
    obtain ⟨_,y,yi,e⟩ := (p.1 _).mp m
    exact ⟨y,yi,e,fun _ => Transitions.value_unique rr e⟩
  exact numbered_small base ⟨i,ik,g,fn,fun _ _ _ e h =>
    inj _ _ _ ((graph _ _).mp e).2 ((graph _ _).mp h).2⟩ p.2.1 p.2.2

theoremₛ all (Z : M.Models ZF) (od : M.IsOrdinal δ) (rr : Fn0_d δ κ r) :
    ∃ f, RankSlice_d δ r κ δ δ f := by
  let I := pairs Z
  obtainₛ (point) f, fn, graph := ⟪x ∈ δ ↦ y ∈ δ | Same_d(x,y)⟫ using I
  case value => exact fun x m => ⟨x,m,rfl,fun _ e => e⟩
  have fixed {x y} (e : Rd_entry_d x y f) : x = y := ((graph _ _).mp e).2
  refine ⟨f,fun x => ⟨fun m => ⟨m,rr.2.1 _ m⟩,And.left⟩,od,
    ⟨⟨fn0_of_function_l (ZF.modelsKP Z) fn,?_,?_⟩,?_⟩⟩
  · exact fun x m => ⟨x,(graph _ _).mpr ⟨m,rfl⟩⟩
  · intro x y z w e h
    rw [fixed e,fixed h]
  exact fun _ _ _ m n => (fixed m).trans (fixed n).symm

end RankSlice_d

end InfinitaryCombinatorics.Jensen.MorassTwo

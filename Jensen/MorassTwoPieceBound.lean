import MorassTwoJointTime
import YesMetaZFC.SetTheory.Card.Cofinality.Boundedness
import YesMetaZFC.SetTheory.DependentChoice

/-! # One time for a short list of requests

Use internal choice for the individual levels. Since the list is
shorter than the cofinality of the last level, every level above
one common bound works for the entire list.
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

theoremₛ short_time_bound (Z : M.Models ZF) (cf : M.IsCofinality (pairs Z) κ ξ)
    (sk : M.mem σ κ) (fn : M.IsSetFunctionFromTo (pairs Z) t σ ξ) :
    ∃ b, M.mem b ξ ∧ ∀ l a, Rd_entry_d l a t → M.mem a b := by
  let I := pairs Z
  obtainₛ R, ran := ⟪ranₛ(t)⟫ using I
  obtain ⟨_,m,up⟩ := (cf.range_bounded_of_domain_mem Z I sk fn ran).exists_bound
  obtain ⟨_,seq⟩ := cf.2.1
  obtain ⟨_,h,lt⟩ := seq.1.2.2 _ m
  refine ⟨_,h,?_⟩
  intro i a e
  rcases up _ ((ran _).mpr ⟨i,e⟩) with rfl|p
  · exact lt
  exact (seq.1.1.mem h).transitive _ lt _ p

theoremₛ Timing.piece (ctx : Timing Z κ γ F N ξ q)
    (choice : M.Models ZFC) (sk : M.mem σ κ) (at₀ : Arrow_d σ γ t) (bξ : M.mem b ξ) :
    ∃ r, M.mem r ξ ∧ ∀ a, M.mem r a → M.mem a ξ →
      ∀ l, M.mem l σ → TimeRequest_d F ξ q t b l a := by
  let I := pairs Z
  let ρ : Env M 5 := (⟨fun _ => F,fun _ => F⟩ : Env M 1) |>.push ξ |>.push q |>.push t |>.push b
  let φ : BinarySchema 5 := {code :=
    closedₛ morassTwoTimeRequest_m (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest}
  have sat l a : φ.denote ρ l a ↔ TimeRequest_d F ξ q t b l a :=
    readₛ morassTwoTimeRequest_sat_l Z.1 ..
  have total (l) (ls : M.mem l σ) : ∃ a, M.mem a ξ ∧ φ.denote ρ l a := by
    obtain ⟨_,h,p⟩ := ctx.request at₀ bξ ls
    exact ⟨_,h,(sat _ _).mpr p⟩
  obtain ⟨_,fn,pick⟩ := ZFC.uniformize_formula_l I choice φ ρ total
  obtain ⟨_,rξ,up⟩ := short_time_bound Z ctx.long.2.1 sk fn
  refine ⟨_,rξ,?_⟩
  intro a ra aξ l ls j y z lj jy cut
  obtain ⟨_,_,e⟩ := fn.2.2 _ ls
  have lt := (ctx.long.1.1.mem aξ).transitive _ ra _ (up _ _ e)
  exact ((sat _ _).mp (pick _ _ e) _ _ _ lj jy cut).later ctx.st ctx.ξn lt aξ

end InfinitaryCombinatorics.Jensen.MorassTwo

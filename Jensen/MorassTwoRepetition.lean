import MorassTwoInduction
import MorassHullBound

/-! # Repetition at the successor cardinal inside ZFC

Each coordinate (i,x) can have at most one last occurrence. Covering
twice by κ-indexed families bounds the exceptional ordinals below the
regular successor of κ, in the model's own cardinal arithmetic.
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


set_predicate Latest_d / morassTwoLatest_m (D U V θ i x y) in M :=
  ⟪(∃ p, Piece_d(D,U,V,θ,i,x,y,p)) ∧
    ∀ z q, Piece_d(D,U,V,θ,i,x,z,q) → ¬ y ∈ z⟫

set_predicate FinalAt_d / morassTwoFinalAt_m (D U V θ i y) in M :=
  ⟪∃ x, Latest_d(D,U,V,θ,i,x,y)⟫

set_predicate Repeated_d / morassTwoRepeated_m (D U V κ θ a) in M :=
  ⟪a ∈ θ ∧ ∀ i ∈ κ, ∀ x y p, Piece_d(D,U,V,θ,i,x,y,p) → a ∈ y →
    ∃ z q, y ∈ z ∧ Piece_d(D,U,V,θ,i,x,z,q)⟫

theoremₛ Latest_d.unique (p : Latest_d D U V θ i x y) (q : Latest_d D U V θ i x z)
    (Z : M.Models ZF) (o : M.IsOrdinal θ) : y = z := by
  obtain ⟨⟨_,v⟩,l⟩ := p
  obtain ⟨⟨_,w⟩,r⟩ := q
  rcases o.compare_eq_l Z.1 v.1 w.1 with e|e|e
  · exact e
  · exact (l _ _ w e).elim
  exact (r _ _ v e).elim

theoremₛ repeated (base : Base Z ω κ) (ht : M.IsHartogsNumber (pairs Z) θ κ)
    (low : Low_d κ U) (D V : M.Domain) : ∃ a, Repeated_d D U V κ θ a := by
  obtain ⟨kt,top⟩ := base.next ht
  obtainₛ A, test := ⟪y ∈ θ | ∃ i ∈ κ, FinalAt_d(D,U,V,θ,i,y)⟫
  let ρ : Env M 4 := (⟨fun _ => D,fun _ => D⟩ : Env M 1) |>.push U |>.push V |>.push θ
  let φ : BinarySchema 4 := {code := closedₛ morassTwoFinalAt_m (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest}
  have read i y : φ.denote ρ i y ↔ FinalAt_d D U V θ i y :=
    readₛ morassTwoFinalAt_sat_l Z.1 ..
  have small : Few_d (pairs Z) θ A := by
    apply top.cover φ ρ (few_mem Z kt)
    · intro i ik B cut
      let ψ : BinarySchema 5 := {code := closedₛ morassTwoLatest_m (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest}
      have next x y : ψ.denote (ρ.push i) x y ↔ Latest_d D U V θ i x y :=
        readₛ morassTwoLatest_sat_l Z.1 ..
      apply top.cover ψ (ρ.push i) (few_mem Z kt)
      · intro x _ C part
        exact top.one fun y z m n =>
          ((next _ _).mp ((part _).mp m).2).unique ((next _ _).mp ((part _).mp n).2) Z ht.1
      intro y yb
      obtain ⟨x,r⟩ := (read i y).mp ((cut _).mp yb).2
      obtain ⟨_,_,⟨_,_,cell,m⟩,_⟩ := r.1
      exact ⟨x,base.ord.transitive _ (low _ ik _ _ cell) _ m,(next _ _).mpr r⟩
    intro y ya
    obtain ⟨_,i,ik,t⟩ := (test _).mp ya
    exact ⟨i,ik,(read _ _).mpr t⟩
  obtain ⟨a,at',h⟩ := top.bounded small
  refine ⟨a,at',?_⟩
  intro i ik x y p r l
  apply Classical.byContradiction
  intro n
  have last : Latest_d D U V θ i x y := ⟨⟨p,r⟩,fun z q v m => n ⟨z,q,m,v⟩⟩
  have ya := h y r.1 ((test _).mpr ⟨r.1,i,ik,x,last⟩)
  exact KP.mem_irrefl_d (ZF.modelsKP Z) a ((ht.1.mem at').transitive _ ya _ l)

end InfinitaryCombinatorics.Jensen.MorassTwo

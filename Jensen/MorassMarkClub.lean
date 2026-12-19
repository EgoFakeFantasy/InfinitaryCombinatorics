import MorassViableRows
import YesMetaZFC.SetTheory.Ideal.ClubBinary

/-! # Closing a row under earlier occurrences

Index obligations by the canonical injection of β into κ. The binary
club theorem of YesMetaZFC closes simultaneously under the label code
and an arbitrary lower bound for the next occurrence.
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

set_predicate MarkedEnd_d / markedEnd_m (Q D β i) in M :=
  ⟪∃ F x, rd_entry0_sat_l(i,F,Q) ∧ EndsAt_d(F,β) ∧
    rd_entry0_sat_l(x,β,F) ∧ rd_entry0_sat_l(i,x,D)⟫

set_predicate MarkClub_d / markClub_m (κ Q D β) in M :=
  ⟪∃ C, Oc_club_d(κ,C) ∧ ∀ i ∈ C, MarkedEnd_d(Q,D,β,i)⟫

set_predicate LaterMark_d / laterMark_m (Q D β f y l i) in M :=
  ⟪∀ b ∈ β, rd_entry0_sat_l(b,y,f) → l ∈ i ∧ MarkedEnd_d(Q,D,b,i)⟫

theoremₛ MarkClub_d.above (m : MarkClub_d κ Q D β) (lk : M.mem l κ) :
    ∃ i, M.mem i κ ∧ M.mem l i ∧ MarkedEnd_d Q D β i := by
  obtain ⟨C,c,h⟩ := m
  obtain ⟨i,ik,n,e⟩ := (Square.club_iff.mpr c).2.1 _ lk
  exact ⟨i,ik,e,h _ n⟩

theoremₛ mark_club (base : Base Z ω κ)
    (inj : M.IsSetInjectionFromTo (pairs Z) f β κ)
    (old : ∀ b, M.mem b β → MarkClub_d κ Q D b) :
    ∃ C, Oc_club_d κ C ∧ ∀ j, M.mem j C → ∀ b, M.mem b β →
      ∀ y, Rd_entry_d b y f → M.mem y j → ∀ l, M.mem l j →
        ∃ i, M.mem i j ∧ M.mem l i ∧ MarkedEnd_d Q D b i := by
  let ρ : Env M 4 := (⟨fun _ => Q,fun _ => Q⟩ : Env M 1) |>.push D |>.push β |>.push f
  let φ : BinarySchema 5 := {
    code := closedₛ laterMark_m
      (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest}
  have read y l i : φ.denote (ρ.push y) l i ↔ LaterMark_d Q D β f y l i :=
    readₛ laterMark_sat_l Z.1 ..
  have total y (_ : M.mem y κ) l (lk : M.mem l κ) :
      ∃ i, M.mem i κ ∧ φ.denote (ρ.push y) l i := by
    by_cases ex : ∃ b, M.mem b β ∧ Rd_entry_d b y f
    · obtain ⟨b,h,e⟩ := ex
      obtain ⟨i,ik,li,m⟩ := (old _ h).above lk
      refine ⟨i,ik,(read _ _ _).mpr ?_⟩
      intro a _ d
      exact ⟨li,inj.2 _ _ _ e d ▸ m⟩
    exact ⟨l,lk,(read _ _ _).mpr fun b h e => (ex ⟨b,h,e⟩).elim⟩
  obtain ⟨C,c,close⟩ := oc_binary_club_l base.choice base.hw base.wk base.reg φ ρ total
  refine ⟨C,c,?_⟩
  intro j jc b h y e yj l lj
  obtain ⟨i,ij,a⟩ := close _ jc _ yj _ lj
  exact ⟨i,ij,(read y l i).mp a b h e⟩

end InfinitaryCombinatorics.Jensen.Morass

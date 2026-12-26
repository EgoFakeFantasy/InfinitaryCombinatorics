import DiamondPlusBound
import MorassSmallCarriers

/-! # Counting the possible club traces

At index i a small layer T contains the whole collapsed level Q.
The full schedule of Q is unique. Together with a finite parameter m
from T it therefore determines at most one club trace. Two internal
small unions count the traces. We add the ordinary subsets of i in T
to form a single family for the two guesses.
-/

noncomputable section
namespace InfinitaryCombinatorics.Jensen.DiamondPlus
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Ideal
open InfinitaryCombinatorics.Jensen.Square InfinitaryCombinatorics.Jensen.Fine
open InfinitaryCombinatorics.Jensen.Morass
open Thinning InfinitaryCombinatorics.Jensen.System Width

universe u
variable {M : Structure.{u}}
variable {ω κ θ α β γ δ ξ η ζ ι τ σ μ ν a b c d e f g h i j k l m n o p q r s t u v w x y z
  A B C D E F G H I J K L N P Q R S T U V W X Y Z' a' b' c' d' e' f' g' h' i' j' k' x' y' z' : M.Domain}
variable {Z : M.Models ZF}


section
variable (I : kpair_convention_l.Interpretation M)

set_predicate Local_d / localPlus_m (ω i Q m y) in M using I :=
  ⟪∃ N D R F, Node_d(ω,Q,Q,N,D,R,F) ∧
    ∀ a, a ∈ y ↔ a ∈ i ∧ Formula.satisfies_isLimitOrdinal_iff(a) ∧ Fix_d(D,F,i,m,a)⟫

set_predicate Trace_d / tracePlus_m (ω i T Q y) in M using I :=
  ⟪∃ m, Incl_d(m,T) ∧ Finite_d(ω,m) ∧ Local_d(ω,i,Q,m,y)⟫

set_predicate Record_d / recordPlus_m (ω i T y) in M using I :=
  ⟪Incl_d(y,i) ∧ (y ∈ T ∨ ∃ Q ∈ T, Trace_d(ω,i,T,Q,y))⟫

end

theoremₛ Local_d.unique (a : Local_d (pairs Z) ω i Q m y) (hw : M.IsOmega ω)
    (b : Local_d (pairs Z) ω i Q m z) : y = z := by
  obtain ⟨N,D,R,F,u,s⟩ := a
  obtain ⟨P,B,W,E,v,t⟩ := b
  obtain ⟨rfl,rfl,rfl,rfl⟩ := u.unique hw v
  exact Z.1.eq_of_same_members _ _ (fun x => (s x).trans (t x).symm)

theoremₛ traces_small (base : Base Z ω κ) (small : Few_d (pairs Z) κ T)
    (all : ∀ y, M.mem y A → Trace_d (pairs Z) ω i T Q y) : Few_d (pairs Z) κ A := by
  obtain ⟨J,j,sj⟩ := base.finite_seeds small
  let ρ : Env M 3 := ((⟨fun _ => ω,fun _ => ω⟩ : Env M 1).push i).push Q
  let φ : BinarySchema 3 := {code := closedₛ (localPlus_m (.bound 4) (.bound 3)
    (.bound 2) (.bound 1) .newest)}
  have read m y : φ.denote ρ m y ↔ Local_d (pairs Z) ω i Q m y :=
    readₛ localPlus_sat_l (pairs Z) Z.1 ..
  apply base.cover φ ρ sj
  · intro m _ D cut
    apply base.one
    intro y z yd zd
    exact ((read _ _).mp ((cut _).mp yd).2).unique base.hw ((read _ _).mp ((cut _).mp zd).2)
  intro y ya
  obtain ⟨m,mt,fin,t⟩ := all _ ya
  exact ⟨m,(j _).mpr ⟨mt,fin⟩,(read _ _).mpr t⟩

theoremₛ records_small (base : Base Z ω κ) (small : Few_d (pairs Z) κ T)
    (all : ∀ y, M.mem y A → Record_d (pairs Z) ω i T y) : Few_d (pairs Z) κ A := by
  obtainₛ B, rest := ⟪y ∈ A | y ∉ T⟫
  have sb : Few_d (pairs Z) κ B := by
    let ρ : Env M 3 := ((⟨fun _ => ω,fun _ => ω⟩ : Env M 1).push i).push T
    let φ : BinarySchema 3 := {code := closedₛ (tracePlus_m (.bound 4) (.bound 3)
      (.bound 2) (.bound 1) .newest)}
    have read Q y : φ.denote ρ Q y ↔ Trace_d (pairs Z) ω i T Q y :=
      readₛ tracePlus_sat_l (pairs Z) Z.1 ..
    apply base.cover φ ρ small
    · intro Q _ D cut
      exact traces_small (i := i) (Q := Q) base small fun y yd =>
        (read _ _).mp ((cut _).mp yd).2
    intro y yb
    obtain ⟨ya,nt⟩ := (rest _).mp yb
    obtain ⟨Q,qt,t⟩ := (all _ ya).2.resolve_left nt
    exact ⟨Q,qt,(read _ _).mpr t⟩
  obtainₛ U, join := ⟪T ∪ B⟫
  apply (base.union small sb join).sub
  intro y ya
  apply (join _).mpr
  by_cases yt : M.mem y T
  · exact .inl yt
  exact .inr ((rest _).mpr ⟨ya,yt⟩)

end InfinitaryCombinatorics.Jensen.DiamondPlus

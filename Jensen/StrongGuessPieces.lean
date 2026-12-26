import StrongGuessWin
import StrongGuessRefine
import MorassSmall
import YesMetaZFC.SetTheory.CollectionChoice

/-! # The internal partition and the local objective

Labels are ordinals below κ. A label serves as the required
length on its piece. Repeated labels cause no problem: only
one successful row is needed in the piece for each target.
The size and cofinality tests are all internal.
-/

noncomputable section
namespace InfinitaryCombinatorics.Jensen.StrongGuessing
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Ideal
open InfinitaryCombinatorics.Jensen.Square
open Thinning InfinitaryCombinatorics.Jensen.System Width

universe u
variable {M : Structure.{u}}
variable {ω κ θ α β γ δ ξ η ζ ι τ σ μ ν ρ a b c d e f g h i j k l m n o p q r s t u v w x y z
  A B C D E F G H I J K L N P Q R S T U V W X Y Z' a' b' c' d' e' f' g' h' i' j' k' x' y' z' : M.Domain}
variable {Z : M.Models ZF}


open InfinitaryCombinatorics.Jensen.Morass

variable (I : kpair_convention_l.Interpretation M) in
set_predicate Long_d / longGuess_m (δ C) in M using I :=
  ⟪∀ τ r, Or_subset_rank_d(C,τ,r) → δ ⊆ τ⟫

variable (I : kpair_convention_l.Interpretation M) in
set_predicate Rich_d / richGuess_m (κ δ z C) in M using I :=
  ⟪Few_d(κ,C) ∧ ((Formula.satisfies_isRegularCardinal_iff(κ) ∧ Long_d(δ,C)) ∨
    ∃ μ ν, Formula.satisfies_isCofinality_iff(μ,κ) ∧
      Formula.satisfies_isCofinality_iff(ν,z) ∧ μ ∈ ν ∧ δ ∈ ν)⟫

variable (I : kpair_convention_l.Interpretation M) in
set_predicate Captures_d / capturesGuess_m (κ θ F H i) in M using I :=
  ⟪∀ D, Oc_club_d(θ,D) → ∃ z C, rd_entry0_sat_l(z,i,H) ∧
    rd_entry0_sat_l(z,C,F) ∧ C ⊆ D ∧ Rich_d(κ,i,z,C)⟫

variable (I : kpair_convention_l.Interpretation M) in
set_predicate Solves_d / solvesGuess_m (κ θ F H i P) in M using I :=
  ⟪∀ T D, Target_d(κ,θ,T,D) → ∃ z C A, rd_entry0_sat_l(z,i,H) ∧
    rd_entry0_sat_l(z,C,F) ∧ C ⊆ D ∧ Mark_d(P,C,A) ∧ Oc_acc_d(A,z) ∧
    Long_d(i,A) ∧ Good_d(κ,P,C,T)⟫

structure Split (Z : M.Models ZF) (κ θ S F H : M.Domain) : Prop where
  rows : Rows Z κ θ S F
  stable : Stable S F H
  labels : ∀ {z i}, Rd_entry_d z i H → M.mem i κ
  cofinal : ∀ δ, M.mem δ κ → ∃ i, M.mem i κ ∧ M.MemberSubset δ i ∧
    Captures_d (pairs Z) κ θ F H i

theoremₛ Long_d.le (h : Long_d (pairs Z) δ C) (o : M.IsOrdinal z)
    (sub : M.MemberSubset C z) (to' : M.IsOrdinal τ) (s : Short τ C) :
    M.MemberSubset δ τ := by
  obtain ⟨_,_,k⟩ := or_subset_rank_l (pairs Z) Z o sub
  exact fun _ m => rank_le Z to' s k _ (h _ _ k _ m)

theoremₛ Long_d.mono (h : Long_d (pairs Z) δ C) (o : M.IsOrdinal z)
    (a : M.MemberSubset C D) (b : M.MemberSubset D z) : Long_d (pairs Z) δ D := by
  intro τ r k
  exact h.le o (fun _ m => b _ (a _ m)) k.1
    (short_subset Z (short_of_rank Z (fun _ m => m) k) a)

theoremₛ Rich_d.mono (h : Rich_d (pairs Z) κ δ z C) (o : M.IsOrdinal z)
    (a : M.MemberSubset C D) (b : M.MemberSubset D z) (small : Few_d (pairs Z) κ D) :
    Rich_d (pairs Z) κ δ z D :=
  ⟨small,h.2.imp (fun p => ⟨p.1,p.2.mono o a b⟩) id⟩

theoremₛ stable_composition (Z : M.Models ZF) (p : Stable S F H)
    (labels : ∀ {z i}, Rd_entry_d z i H → M.mem i κ)
    (f : M.IsSetFunctionFromTo (pairs Z) R κ U) :
    ∃ K, Stable S F K ∧ ∀ z i P, Rd_entry_d z i H → Rd_entry_d i P R → Rd_entry_d z P K := by
  let I := pairs Z
  obtainₛ (point) K, fn, read := ⟪z ∈ S ↦ P ∈ U |
    ∃ i, rd_entry0_sat_l(z,i,H) ∧ rd_entry0_sat_l(i,P,R)⟫ using I
  case value =>
    intro z m
    obtain ⟨i,e⟩ := p.get z m
    obtain ⟨P,n,g⟩ := f.2.2 i (labels e)
    refine ⟨P,n,⟨i,e,g⟩,?_⟩
    rintro Q ⟨j,t,k⟩
    obtain rfl := p.unique e t
    exact f.1.2 _ _ _ g k
  refine ⟨K,⟨table_of_function Z fn,?_⟩,fun z i P e g =>
    (read _ _).mpr ⟨p.key e,i,e,g⟩⟩
  intro z C y u v e m a h k
  obtain ⟨i,t,b⟩ := ((read _ _).mp h).2
  obtain ⟨j,s,d⟩ := ((read _ _).mp k).2
  obtain rfl := p.same e m a t s
  exact f.1.2 _ _ _ d b

end InfinitaryCombinatorics.Jensen.StrongGuessing

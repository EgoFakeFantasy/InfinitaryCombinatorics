import MorassRule

/-! # Requesting simultaneous maps at a row

S assigns sets of required entries to row indices. A choice must
honor all entries together whenever any admissible extension of
the actual prefix does so. The request is invariant under removal of
irrelevant registry entries.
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

set_predicate Requested_d / requested_m (S h A) in M :=
  ⟪∀ Q, rd_entry0_sat_l(h,Q,S) → ∀ i ∈ h, ∀ f,
    rd_entry0_sat_l(i,f,Q) → rd_entry0_sat_l(i,f,A)⟫

set_predicate Selected_d / selectedRow_m (κ R S D h w A) in M :=
  ⟪GoodRow_d(κ,R,D,h,w,A) ∧
    ((∃ v B, GoodRow_d(κ,R,D,h,v,B) ∧ Requested_d(S,h,B)) → Requested_d(S,h,A))⟫

theoremₛ Selected_d.change (r : Selected_d κ R S D h w A)
    (same : ∀ i, M.mem i h → ∀ v B, Cell_d E i v B ↔ Cell_d D i v B) :
    Selected_d κ R S E h w A := by
  refine ⟨r.1.change same,?_⟩
  rintro ⟨v,B,a,b⟩
  exact r.2 ⟨v,B,a.change (fun i ih u C => (same i ih u C).symm),b⟩

theoremₛ Selected_d.recode (r : Selected_d κ R S D h w A) (o : M.IsOrdinal h)
    (e : ∀ i, M.mem i h → ∀ f, Rd_entry_d i f B ↔ Rd_entry_d i f A) :
    Selected_d κ R S D h w B :=
  ⟨r.1.recode o e,fun ex Q m i ih f a => (e i ih f).mpr (r.2 ex Q m i ih f a)⟩

theoremₛ select_row (S : M.Domain) (ex : ∃ w A, GoodRow_d κ R D h w A) :
    ∃ w A, Selected_d κ R S D h w A := by
  by_cases yes : ∃ v B, GoodRow_d κ R D h v B ∧ Requested_d S h B
  · obtain ⟨v,B,a,b⟩ := yes
    exact ⟨v,B,a,fun _ => b⟩
  obtain ⟨w,A,a⟩ := ex
  exact ⟨w,A,a,fun g => (yes g).elim⟩

end InfinitaryCombinatorics.Jensen.Morass

import MorassUnmarkedLimit
import MorassLongChain
import MorassSegmentSystem

/-! # Position tables for comparisons

G stores graphs of partial comparisons between ordinary rows.
S records the placement of each ordinary row in the growing simplified
diagram. The row numbers can change, for example when inserting the two
successor rows used for padding and splitting.

Only comparisons strictly below h are required to be realized. Arrows
ending at h will produce paths without a pre-existing row there.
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

set_predicate Recorded_d / recordedMorass_m (S i k F) in M :=
  ⟪∃ z ∈ S, Rd_triple_d(z,i,k,F)⟫

set_predicate Located_d / locatedMorass_m (S i x k a) in M :=
  ⟪∃ F, Recorded_d(S,i,k,F) ∧ rd_entry0_sat_l(x,a,F)⟫

set_predicate Incoming_d / incomingMorass_m (G i x j y) in M :=
  ⟪∃ f, Recorded_d(G,i,j,f) ∧ rd_entry0_sat_l(x,y,f)⟫

set_predicate CofinalNode_d / cofinalNode_m (G h y) in M :=
  ⟪∀ l ∈ h, ∃ i ∈ h, l ∈ i ∧ ∃ x, Incoming_d(G,i,x,h,y)⟫

set_predicate Addresses_d / addressesMorass_m (D h S) in M :=
  ⟪(∀ i x k a, i ∈ h → Located_d(S,i,x,k,a) →
      k ∈ h ∧ (Same_d(i,k) ∨ i ∈ k) ∧ Pt_d(D,k,a)) ∧
    (∀ i x k a j y l b, i ∈ h → j ∈ h → Located_d(S,i,x,k,a) → Located_d(S,j,y,l,b) →
      (i ∈ j ↔ k ∈ l) ∧ (Same_d(i,j) ↔ Same_d(k,l))) ∧
    ∀ i x k a y b, i ∈ h → Located_d(S,i,x,k,a) → Located_d(S,i,y,k,b) →
      (x ∈ y ↔ a ∈ b) ∧ (Same_d(x,y) ↔ Same_d(a,b))⟫

/-- Cancellation for two incoming comparisons, including a simultaneous
reading at every lower coordinate of the smaller one. -/
set_predicate Branching_d / branchingMorass_m (G h) in M :=
  ⟪∀ i ∈ h, ∀ j ∈ h, i ∈ j → ∀ f g x y z,
    Recorded_d(G,i,h,f) → Recorded_d(G,j,h,g) →
    rd_entry0_sat_l(x,z,f) → rd_entry0_sat_l(y,z,g) →
    ∃ r, Recorded_d(G,i,j,r) ∧ rd_entry0_sat_l(x,y,r) ∧
      ∀ a ∈ x, ∀ b, rd_entry0_sat_l(a,b,f) →
        ∃ c, rd_entry0_sat_l(a,c,r) ∧ rd_entry0_sat_l(c,b,g)⟫

set_predicate RealizesBelow_d / realizesBelow_m (G D h S) in M :=
  ⟪∀ i ∈ h, ∀ j ∈ h, i ∈ j → ∀ f x y k a l b,
    Recorded_d(G,i,j,f) → rd_entry0_sat_l(x,y,f) →
    Located_d(S,i,x,k,a) → Located_d(S,j,y,l,b) →
    ∃ g, Map_d(D,k,l,g) ∧ rd_entry0_sat_l(a,b,g) ∧
      ∀ t ∈ x, ∀ v u, rd_entry0_sat_l(t,v,f) → Located_d(S,i,t,k,u) →
        ∃ w, Located_d(S,j,v,l,w) ∧ rd_entry0_sat_l(u,w,g)⟫

set_predicate Prepared_d / preparedMorass_m (G D h S) in M :=
  ⟪Addresses_d(D,h,S) ∧ Branching_d(G,h) ∧ RealizesBelow_d(G,D,h,S) ∧
    ∀ i ∈ h, ∀ x y, Incoming_d(G,i,x,h,y) → ∃ k a, Located_d(S,i,x,k,a)⟫

set_predicate Visit_d / visitMorass_m (G h S y k a) in M :=
  ⟪∃ i ∈ h, ∃ x, Incoming_d(G,i,x,h,y) ∧ Located_d(S,i,x,k,a)⟫

set_predicate Thread_d / threadMorass_m (G D h S y p) in M :=
  ⟪Path_d(D,h,p) ∧ ∀ k a, Visit_d(G,h,S,y,k,a) → rd_entry0_sat_l(k,a,p)⟫

theoremₛ Addresses_d.place (s : Addresses_d D h S)
    (ih : M.mem i h) (a : Located_d S i x k u) :
    M.mem k h ∧ (i = k ∨ M.mem i k) ∧ Pt_d D k u := s.1 _ _ _ _ ih a

theoremₛ Addresses_d.rows (s : Addresses_d D h S) (ih : M.mem i h) (jh : M.mem j h)
    (a : Located_d S i x k u) (b : Located_d S j y l v) :
    (M.mem i j ↔ M.mem k l) ∧ (i = j ↔ k = l) := s.2.1 _ _ _ _ _ _ _ _ ih jh a b

theoremₛ Addresses_d.order (s : Addresses_d D h S)
    (ih : M.mem i h) (a : Located_d S i x k u) (b : Located_d S i y k v) :
    (M.mem x y ↔ M.mem u v) ∧ (x = y ↔ u = v) := s.2.2 _ _ _ _ _ _ ih a b

end InfinitaryCombinatorics.Jensen.Morass

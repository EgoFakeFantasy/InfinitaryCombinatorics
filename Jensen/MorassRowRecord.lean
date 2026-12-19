import MorassComparisonStep

/-! # Comparison tables and the records kept at a limit row

The input table has only ordinals, partial comparisons and row
lengths. Full arrows belong to the constructed diagram. A record
at i stores its placement at i + 2, with both kinds of gap control.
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

set_predicate Sources_d / sourcesMorass_m (κ B G) in M :=
  ⟪∀ i ∈ κ, ∀ x j y, Incoming_d(G,i,x,j,y) →
    Formula.satisfies_isLimitOrdinal_iff(i) ∧ ∀ z, rd_entry0_sat_l(i,z,B) → x ∈ z⟫

set_predicate LocalRules_d / localRulesMorass_m (κ B G) in M :=
  ⟪∀ h ∈ κ, Formula.satisfies_isLimitOrdinal_iff(h) →
    Branching_d(G,h) ∧ NodeLaws_d(G,h) ∧ NodeAgreement_d(G,h) ∧
    ∃ z ∈ κ, rd_entry0_sat_l(h,z,B) ∧ RowDemand_d(G,h,z)⟫

set_predicate ComparisonSystem_d / comparisonSystem_m (κ θ B G) in M :=
  ⟪Sources_d(κ,B,G) ∧ LocalRules_d(κ,B,G) ∧ Branching_d(G,κ) ∧ NodeLine_d(G,κ,θ)⟫

set_predicate Positions_d / positionsMorass_m (S i k H) in M :=
  ⟪∀ x l a, Located_d(S,i,x,l,a) ↔ (Same_d(l,k) ∧ rd_entry0_sat_l(x,a,H))⟫

set_predicate RowRecord_d / rowRecord_m (G B D S i r k z H w) in M :=
  ⟪Formula.satisfies_isSuccessor_iff(r,i) ∧ Formula.satisfies_isSuccessor_iff(k,r) ∧
    rd_entry0_sat_l(i,z,B) ∧ Formula.satisfies_isOrdinal_iff(z) ∧ Positions_d(S,i,k,H) ∧
    (∃ C, Cell_d(D,k,w,C)) ∧ Arrow_d(z,w,H) ∧
    LiftsInto_d(G,D,S,i,k,H) ∧ StallInto_d(G,D,i,S,k,H) ∧
    (∀ x a, rd_entry0_sat_l(x,a,H) → ¬ CofinalNode_d(G,i,x) → JumpSite_d(D,i,k,a)) ∧
    ∃ u A, Cell_d(D,i,u,A) ∧ RigidPause_d(D,i,r,u)⟫

set_predicate Ledger_d / ledgerMorass_m (G B D S n) in M :=
  ⟪∀ i ∈ n,
    (Formula.satisfies_isLimitOrdinal_iff(i) →
      ∃ r k z H w, k ∈ n ∧ RowRecord_d(G,B,D,S,i,r,k,z,H,w)) ∧
    ∀ x k a, Located_d(S,i,x,k,a) → Formula.satisfies_isLimitOrdinal_iff(i)⟫

set_predicate Built_d / builtMorass_m (κ G B D S n) in M :=
  ⟪Formula.satisfies_isOrdinal_iff(n) ∧ Diagram_d(D,n) ∧ NarrowLevels_d(D,n,κ) ∧
    Straighten_d(D,n) ∧ Ledger_d(G,B,D,S,n)⟫

theoremₛ Built_d.stage (b : Built_d κ G B D S n) (Z : M.Models ZF) : Stage Z D n :=
  ⟨b.1,b.2.1⟩

theoremₛ Built_d.book (b : Built_d κ G B D S n) : Ledger_d G B D S n := b.2.2.2.2

theoremₛ Ledger_d.lookup (book : Ledger_d G B D S n)
    (in' : M.mem i n) (ka : Located_d S i x k a) :
    M.IsLimitOrdinal i ∧ M.mem k n ∧
      ∃ r z H w, RowRecord_d G B D S i r k z H w ∧ Rd_entry_d x a H := by
  have lim := (book _ in').2 _ _ _ ka
  obtain ⟨r,l,z,H,w,ln,rec'⟩ := (book _ in').1 lim
  obtain ⟨rfl,xa⟩ := (rec'.2.2.2.2.1 _ _ _).mp ka
  exact ⟨lim,ln,r,z,H,w,rec',xa⟩

theoremₛ Ledger_d.incoming (book : Ledger_d G B D S n)
    (sub : M.MemberSubset n κ) (src : Sources_d κ B G)
    (in' : M.mem i n) (e : Incoming_d G i x j y) : ∃ k a, Located_d S i x k a := by
  obtain ⟨lim,dom⟩ := src _ (sub _ in') _ _ _ e
  obtain ⟨_,k,z,H,_,_,_,_,iz,_,pos,_,rank,_⟩ := (book _ in').1 lim
  obtain ⟨a,xa⟩ := rank.get (dom _ iz)
  exact ⟨k,a,(pos _ _ _).mpr ⟨rfl,xa⟩⟩

end InfinitaryCombinatorics.Jensen.Morass

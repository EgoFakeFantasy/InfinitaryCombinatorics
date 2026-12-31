import Formalizations.CHBracket.PoolHistory
import Formalizations.CHBracket.LastCofinal
import Formalizations.CHBracket.LastTests

/-!
# The row and pair invariants for the signed vertex recursion

A row consists of an actual vertex and a set of refinements. Each later
pool gives refinements at every grade of every member of an earlier pool.
-/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
open Set Filter Cardinal
open scoped Classical
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
open YesMetaZFC.SetTheory.InnerModel
open Axiomatization Axiomatization.Inside
namespace Relative

namespace Alternating
open InfinitaryCombinatorics.CountableSupport
open YesMetaZFC.Model.Forcing.Internal
variable {S : Structure.{1}} (Z : S.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)
local_alias "pairs" => kpair_interpretation_l S (And.left Z) (KP.exists_pair (ZF.modelsKP zf))

variable {κ X Y A B R C Q : S.Domain}
namespace Pool
open Characteristics.Towers
variable {w D H V U L T W F G J E K O P N I₀ I₁ α β γ δ η ν ξ ζ
  f g h c d a b p q r s t u v x y z i j k l m n o : S.Domain}
local_alias "seq" => fun F i => S.IsSetFunction pairs F ∧ S.IsDomainOf pairs i F
local_alias "func" => S.IsSetFunctionFromTo pairs
local_alias "card" => S.CardinalLessOrEqual pairs
local_alias "Inf" => S.IsInfiniteCardinal pairs w X
open Object Last
variable {M γ₀ δ₀ ν₀ ν₁ x₀ x₁ B₀ B₁ : S.Domain}

variable (I : kpair_convention_l.Interpretation S) in
set_predicate Compatible_d / compatible_m (K f g c a b i j) in S using I :=
  ⟪Opposite_d(K,f,g,i,j) ∨ (Edge_d(c,i,j,a) ∨ Edge_d(c,i,j,b))⟫

variable (I : kpair_convention_l.Interpretation S) in
set_predicate Row_d / row_m (w X κ A Q R J H K f g T ν z) in S using I :=
  ⟪∃ x B, kpair0_sat_l(z,x,B) ∧ x ∈ κ ∧ x ∈ H ∧
    (∃ V, rd_entry0_sat_l(ν,V,T) ∧ Fits_d(K,f,g,x,V)) ∧
    B ⊆ Q ∧ Formula.satisfies_cardinalLessOrEqual_iff(B,X) ∧ Covers_d(w,R,A,B) ∧
    ∀ q ∈ B, rd_entry0_sat_l(x,q,J)⟫

variable (I : kpair_convention_l.Interpretation S) in
set_predicate Across_d / across_m (w R J K f g c a b z y) in S using I :=
  ⟪∃ i B j C, kpair0_sat_l(z,i,B) ∧ kpair0_sat_l(y,j,C) ∧ i ∈ j ∧
    Compatible_d(K,f,g,c,a,b,i,j) ∧ Covers_d(w,R,B,C) ∧
    ∀ q ∈ C, rd_entry0_sat_l(i,q,J)⟫

variable (I : kpair_convention_l.Interpretation S) in
set_predicate Next_d / next_m (w X κ A Q R J H K f g T c a b F y) in S using I :=
  ⟪∃ η, Formula.satisfies_isDomain_iff(η,F) ∧ Row_d(w,X,κ,A,Q,R,J,H,K,f,g,T,η,y) ∧
    ∀ ν z, rd_entry0_sat_l(ν,z,F) → Across_d(w,R,J,K,f,g,c,a,b,z,y)⟫

variable {I : kpair_convention_l.Interpretation S}

theorem row_read (r : Row_d I w X κ A Q R J H K f g T ν z) (t : KPair_d S z x B) :
    S.mem x κ ∧ S.mem x H ∧ (∃ V, Rd_entry_d ν V T ∧ Fits_d (S := S) K f g x V) ∧
      S.MemberSubset B Q ∧ S.CardinalLessOrEqual I B X ∧ Covers_d (S := S) w R A B ∧
        ∀ q, S.mem q B → Rd_entry_d x q J := by
  obtain ⟨i,C,l,e⟩ := r
  obtain ⟨rfl,rfl⟩ := kpair_injective_l _ t l
  exact e

theorem across_read (r : Across_d I w R J K f g c a b z y)
    (t : KPair_d S z i B) (u : KPair_d S y j C) :
    S.mem i j ∧ Compatible_d I K f g c a b i j ∧ Covers_d (S := S) w R B C ∧
      ∀ q, S.mem q C → Rd_entry_d i q J := by
  obtain ⟨i',B',j',C',l,k,e⟩ := r
  obtain ⟨rfl,rfl⟩ := kpair_injective_l _ t l
  obtain ⟨rfl,rfl⟩ := kpair_injective_l _ u k
  exact e

structure Record (I : kpair_convention_l.Interpretation S)
    (w X κ A Q R J H K f g T c a b F η : S.Domain) : Prop where
  fn : S.IsSetFunction I F ∧ S.IsDomainOf I η F
  rows : ∀ ν z, Rd_entry_d ν z F → Row_d I w X κ A Q R J H K f g T ν z
  linked : ∀ ν ξ z y, S.mem ν ξ → Rd_entry_d ν z F → Rd_entry_d ξ y F →
    Across_d I w R J K f g c a b z y

theorem Record.parts (r : Record I w X κ A Q R J H K f g T c a b F η) : Parts κ Q F := by
  intro ν z n
  obtain ⟨x,B,t,h,_,_,s,_⟩ := r.rows ν z n
  exact ⟨x,B,t,h,s⟩

theorem Record.small (r : Record I w X κ A Q R J H K f g T c a b F η) :
    ∀ ν z x B, Rd_entry_d ν z F → KPair_d S z x B → S.CardinalLessOrEqual I B X :=
  fun _ _ _ _ n p => (row_read (r.rows _ _ n) p).2.2.2.2.1

end Pool
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end

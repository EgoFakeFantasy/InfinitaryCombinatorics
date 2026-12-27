import Formalizations.CHBracket.PoolFusion

/-!
# Small sets of refinements and simultaneous large-set requests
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

set_predicate Covers_d / covers_m (w R A B) in S :=
  ⟪∀ p ∈ A, ∀ k ∈ w, ∃ q ∈ B, Triple_d(R,k,q,p)⟫

set_predicate Admit_d / admit_m (Q R J E H x W) in S :=
  ⟪∃ p k, kpair0_sat_l(x,p,k) ∧ ∀ j ∈ W, j ∈ H →
    ∃ q ∈ Q, Triple_d(R,k,q,p) ∧ All_d(J,E,q) ∧ rd_entry0_sat_l(j,q,J)⟫

set_predicate Reply_d / reply_m (R J E j x q) in S :=
  ⟪∃ p k, kpair0_sat_l(x,p,k) ∧ Triple_d(R,k,q,p) ∧ All_d(J,E,q) ∧ rd_entry0_sat_l(j,q,J)⟫

include Z

theoremₛ range_small (o : S.IsOrdinal X) (s : card A X) (m : func f A B) :
    ∃ T, S.MemberSubset T B ∧ card T X ∧ ∀ y, S.mem y T ↔ ∃ x, Rd_entry_d x y f := by
  obtain ⟨T,t⟩ := ZF.exists_range_of_setFunction zf pairs m.1 m.2.1
  refine ⟨T,fun _ h => m.output_mem_of_pairMember ((t _).mp h).choose_spec,?_,t⟩
  have a : func f A T := by
    refine ⟨m.1,m.2.1,fun x u => ?_⟩
    obtain ⟨y,_,h⟩ := m.2.2 x u
    exact ⟨y,(t y).mpr ⟨_,h⟩,h⟩
  apply ZF.ordinal_image_bound_l pairs zf o s a
  intro y h
  obtain ⟨x,b⟩ := (t _).mp h
  exact ⟨_,m.input_mem_of_pairMember b,b⟩

theoremₛ choose_small {n : ℕ} (o : S.IsOrdinal X) (s : card A X)
    (φ : BinarySchema n) (ρ : Env S n) (rel : S.Domain → S.Domain → Prop)
    (read : ∀ x y, φ.denote ρ x y ↔ rel x y)
    (supply : ∀ x, S.mem x A → ∃ y, S.mem y B ∧ rel x y) :
    ∃ T, S.MemberSubset T B ∧ card T X ∧ (∀ y, S.mem y T → ∃ x, S.mem x A ∧ rel x y) ∧
      ∀ x, S.mem x A → ∃ y, S.mem y T ∧ rel x y := by
  obtain ⟨f,g,h⟩ := ZFC.uniformize_formula_l pairs Z φ ρ (X := A) (Y := B) (by
    intro x a
    obtain ⟨y,m,b⟩ := supply _ a
    exact ⟨y,m,(read _ _).mpr b⟩)
  obtain ⟨T,t,r,v⟩ := range_small Z o s g
  refine ⟨T,t,r,?_,?_⟩
  · intro y b
    obtain ⟨x,k⟩ := (v _).mp b
    exact ⟨x,g.input_mem_of_pairMember k,(read _ _).mp (h _ _ k)⟩
  intro x a
  obtain ⟨y,_,k⟩ := g.2.2 x a
  exact ⟨y,(v _).mpr ⟨x,k⟩,(read _ _).mp (h _ _ k)⟩

theoremₛ questions (hw : S.IsOmega w) (inf : Inf) (s : card A X) :
    ∃ P, S.IsCartesianProduct pairs P A w ∧ card P X := by
  obtain ⟨P,u⟩ := KP.kprod_exists_l kp A w
  exact ⟨P,u,ZF.infinite_product_l pairs zf hw inf s inf.2 u⟩

end Pool
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end

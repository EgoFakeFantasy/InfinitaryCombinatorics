import Formalizations.UniversalNull.MeshReflection
import Formalizations.UniversalNull.MeanIndicator
import Formalizations.UniversalNull.FiniteRequirements

/-! An event x labels a unit-interval value in the extension. Store the
entire family as one subset of A × (ω × ω), so the existing truth graph
for membership produces one ground table. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.Samples
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport InfinitaryCombinatorics.CountableSupport.CantorMass
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "ent" => Entry_d M
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)
local_alias "fn" => M.IsSetFunctionFromTo pairs
variable {w P X T R b D V k l m n i j p q r f g h x y a c d s t : M.Domain}
variable {I U J F G H K A S z B E Y W L Q : M.Domain}
open Birth
variable {C O N v u o : M.Domain}
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "fin" => Finite_d pairs w
local_alias "prod" => M.IsCartesianProduct pairs
variable {a₀ a₁ c₀ c₁ j₀ j₁ t₀ t₁ f₀ f₁ D₀ D₁ d₀ d₁ X₀ X₁ Y₀ Y₁ u₀ u₁ r₀ r₁ : M.Domain}
open Mesh
open Average Forest
namespace Pricing
variable {k₀ k₁ m₀ m₁ n₀ n₁ p₀ p₁ b₀ b₁ e₀ e₁ x₀ x₁ y₀ y₁ v₀ v₁ g₀ g₁ : M.Domain}
variable {Z₀ M₀ N₀ B₀ T₀ R₀ W₀ W₁ w₀ w₁ β γ δ σ τ : M.Domain}

section
variable (M : Structure.{u})
set_predicate Label_d / label_m (a x n k) in M :=
  ⟪∃ h, kpair_sat_l(h,n,k) ∧ kpair_sat_l(a,x,h)⟫

set_predicate Mark_d / mark_m (T x n k Y) in M :=
  ⟪∃ a, Label_d(a,x,n,k) ∧ entry_sat_l(a,Y,T)⟫

set_predicate Table_d / table_m (w A B T) in M :=
  ⟪∀ x ∈ A, ∀ n ∈ w, ∀ k ∈ w, ∃ Y ∈ B, Mark_d(T,x,n,k,Y) ∧
    ∀ W, Mark_d(T,x,n,k,W) → Formula.satisfies_extensionalEq_iff_eq(Y,W)⟫
end

section
variable (K₀ : kpair_convention_l.Interpretation M)
set_predicate Payoff_d / payoff_m (w t x r) in M using K₀ :=
  ⟪unitReal_sat_l(w,r) ∧ ∀ n ∈ w, ∀ k ∈ w,
     entry_sat_l(n,k,r) ↔ ∃ a ∈ t, label_sat_l(a,x,n,k)⟫

set_predicate Reading_d / reading_m (w T U x r) in M using K₀ :=
  ⟪unitReal_sat_l(w,r) ∧ ∀ n ∈ w, ∀ k ∈ w,
     entry_sat_l(n,k,r) ↔ ∃ Y ∈ U, mark_sat_l(T,x,n,k,Y)⟫

set_predicate Column_d / column_m (w J F T x f) in M using K₀ :=
  ⟪profile_sat_l(w,J,f) ∧ ∀ j ∈ J, ∀ U r, entry_sat_l(j,U,F) →
    entry_sat_l(j,r,f) → Reading_d(w,T,U,x,r)⟫
end

include Z in
theoremₛ label_exists (x n k : M.Domain) : ∃ a, Label_d M a x n k := by
  obtain ⟨h,nh⟩ := (pairs).total n k
  obtain ⟨a,xa⟩ := (pairs).total x h
  exact ⟨a,h,nh,xa⟩

include Z in
theoremₛ label_unique (u : Label_d M a x n k) (v : Label_d M b x n k) : a = b := by
  obtain ⟨i,ni,ai⟩ := u
  obtain ⟨j,nj,bj⟩ := v
  have e := kpair_unique_l M Z.1 ni nj
  subst j
  exact kpair_unique_l M Z.1 ai bj

include Z in
theoremₛ make_table (pw : prod E w w) (pe : prod I A E)
    (reg : Regular_d M D V B S z) (graph : Birth.Graph_d zf D V b t I T) :
    Table_d M w A B T := by
  obtain ⟨_,_,ff,law⟩ := graph
  intro x hx n hn k hk
  obtain ⟨a,h,nh,ah⟩ := label_exists Z x n k
  have key : Label_d M a x n k := ⟨h,nh,ah⟩
  have ai := (pe a).mpr ⟨x,hx,h,(pw h).mpr ⟨n,hn,k,hk,nh⟩,ah⟩
  obtain ⟨Y,_,ay⟩ := ff.2.2 a ai
  refine ⟨Y,(reg.1 Y).mpr (law _ _ ay).1,⟨a,key,ay⟩,?_⟩
  rintro W ⟨v,vk,vw⟩
  exact ff.1.2 _ _ _ ay ((label_unique Z vk key) ▸ vw)

theoremₛ mark_mem (tab : Table_d M w A B T) (hx : M.mem x A)
    (hn : M.mem n w) (hk : M.mem k w) (m : Mark_d M T x n k Y) : M.mem Y B := by
  obtain ⟨W,wb,_,eq⟩ := tab x hx n hn k hk
  exact eq Y m ▸ wb

end Pricing
end InfinitaryCombinatorics.Formalizations.UniversalNull.Samples

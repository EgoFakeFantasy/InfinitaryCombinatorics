import Formalizations.UniversalNull.VoterColumn
import Formalizations.UniversalNull.MeanPositive
import Formalizations.UniversalNull.MeanIndicator

/-! Positivity is only required to be possible, separately at each
nonzero event. A single trial filter is used for every column. -/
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
set_predicate Live_d / live_m (w A o z T) in M :=
  ⟪∀ x ∈ A, ¬ Formula.satisfies_extensionalEq_iff_eq(x,o) →
    ∃ n ∈ w, ∃ k ∈ w, (∃ i, i ∈ k) ∧
      ∃ Y, mark_sat_l(T,x,n,k,Y) ∧ ¬ Formula.satisfies_extensionalEq_iff_eq(Y,z)⟫
end

variable (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (ord : Cond_order_d M D V D)
variable (hw : M.IsOmega w) (reg : Regular_d M D V B S z)
    (alg : BooleanZF.Cba_d pairs B S z) (tab : Table_d M w A B T)
    (st : State_d pairs B S z U) (hx : M.mem x A)
variable (real : Realizations Z D V w A R o L T)
variable (panel : Panel_d pairs B S z J F) (tr : Trials_d pairs w J I H)
    (ultra : FilterZF.Maximal_d (ℳ := M) I H)
    (pos : Positive_d pairs w B z H F)

theoremₛ mesh_zero {hw : M.IsOmega w} {a : Mesh Z hw} (h : ∀ i, ¬ M.mem i a.val) : a = 0 :=
  le_antisymm (inc Z (fun i hi => (h i hi).elim)) (Mesh.nonneg _)

include hw tab hx tr pos in
theoremₛ price_at_mark
    (marked : ∃ n, M.mem n w ∧ ∃ k, M.mem k w ∧ (∃ i, M.mem i k) ∧
      ∃ Y, Mark_d M T x n k Y ∧ Y ≠ z)
    (col : Column_d pairs w J F T x f) (mr : Mean_d pairs w H f r) :
    NonzeroValue_d M r := by
  obtain ⟨n,hn,k,hk,h,Y,mark,yn⟩ := marked
  obtain ⟨l,hl,freq⟩ := pos _ (mark_mem tab hx hn hk mark) yn
  apply mean_positive Z hw tr col.1 mr ⟨n,hn⟩ ⟨l,hl⟩ freq
  rintro j hj ⟨U,ju,yu⟩
  have read := reading_at Z col hj ju
  have eq := read.1.1.1.2 _ _ _ ((read.2 _ hn _ hk).mpr ⟨Y,yu,mark⟩)
    (digit_entry read.1 (⟨n,hn⟩ : Mesh Z hw))
  exact (Mesh.pos_iff _).mpr (eq ▸ h)

include hw tab hx tr pos in
theoremₛ price_positive (live : Live_d M w A o z T) (nz : x ≠ o)
    (col : Column_d pairs w J F T x f) (mr : Mean_d pairs w H f r) :
    NonzeroValue_d M r := by
  exact price_at_mark Z hw tab hx tr pos (live x hx nz) col mr

include onto ord hw reg alg hx real panel tr ultra in
theoremₛ price_indicator (col : Column_d pairs w J F T x f)
    (mr : Mean_d pairs w H f r) (yb : M.mem Y B) (yx : ent Y x L)
    (lim : Limit_d pairs w H F Y s) : ValueEq_d M r s := by
  obtain ⟨_,_,ff,states⟩ := panel
  refine mean_indicator Z hw col.1 ?_ ?_ tr ultra mr lim
  · rintro j hj ⟨U,ju,yu⟩ n
    have read := reading_at Z col hj ju
    exact Mesh.ext ((voter_indicator Z enum onto ord reg alg (states _ _ ju) hx real read
      (digit_entry read.1 n) yb yx).1 yu)
  intro j hj no n
  obtain ⟨U,_,ju⟩ := ff.2.2 _ hj
  have read := reading_at Z col hj ju
  exact mesh_zero Z ((voter_indicator Z enum onto ord reg alg (states _ _ ju) hx real read
    (digit_entry read.1 n) yb yx).2 (fun yu => no ⟨U,ju,yu⟩))

include onto ord hw reg hx real panel tr in
theoremₛ price_endpoints (col : Column_d pairs w J F T x f)
    (mr : Mean_d pairs w H f r) :
    (x = o → ∀ n k, ent n k r → ∀ i, ¬ M.mem i k) ∧
    ((∀ y, M.mem y A → ent y x R) → ∀ n k, ent n k r → k = n) := by
  obtain ⟨_,_,ff,states⟩ := panel
  constructor
  · intro eq n k nk
    refine mean_zero Z hw tr col.1 mr ?_ nk
    intro j hj m
    obtain ⟨U,_,ju⟩ := ff.2.2 _ hj
    have read := reading_at Z col hj ju
    exact mesh_zero Z ((voter_endpoints Z enum onto ord reg (states _ _ ju) hx real read
      (digit_entry read.1 m)).1 eq)
  intro all n k nk
  refine mean_one Z hw tr col.1 mr ?_ nk
  intro j hj m
  obtain ⟨U,_,ju⟩ := ff.2.2 _ hj
  have read := reading_at Z col hj ju
  exact Mesh.ext ((voter_endpoints Z enum onto ord reg (states _ _ ju) hx real read
    (digit_entry read.1 m)).2 all)

end Pricing
end InfinitaryCombinatorics.Formalizations.UniversalNull.Samples

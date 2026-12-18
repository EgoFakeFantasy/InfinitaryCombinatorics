import HullGrowth
import YesMetaZFC.Model.SetTheory.TransfiniteChoice

/-! Internal towers by transfinite dependent choice. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace Submatrix
open Matrix
open YesMetaZFC.SetTheory.Internal
variable {w A B C D E F G H I J K L P Q R S T U V W X Y Z' t r s u v p q x y z a b c d e f g h k l m n i j α β γ δ ν N χ o ω μ θ κ ψ ρ σ τ η ι ε ξ ζ : M.Domain}
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "ent" => Entry_d M
local_alias "func" => M.IsSetFunctionFromTo pairs
local_alias "ord" => M.IsOrdinal
local_alias "order" => Cond_order_d M
local_alias "cmp" => Cmp_d M
variable {Ω : M.Domain → Prop}
local_alias "cut" => fun a => M.mem a B ∧ Ω a
local_alias "small" => extension_l M zf B R B (fun a => M.mem a B ∧ Ω a)
local_alias "large" => extension_l M zf D V D Ω

variable {A' B' R' V' C' D' P' Q' S' T' F' G' X' Y' N' : M.Domain}
variable (M : Structure.{u}) in
set_predicate Prior_d / prior_m (A f H) in M :=
  ⟪∀ x, x ∈ H ↔ x ∈ A ∨ ∃ i U, entry_sat_l(i,U,f) ∧ x ∈ U⟫

/-- At a limit stage there may be no last value. Use exactly
the previous union together with the original seed. -/
theoremₛ prior (hw : M.IsOmega w) (big : M.IsInfiniteCardinal pairs w θ)
    (size : card A θ) (len : card δ θ) (sq : M.IsSequenceOfLength pairs f δ)
    (bound : ∀ i U, ent i U f → card U θ) :
    ∃ H, Prior_d M A f H ∧ card H θ := by
  obtain_dep ⟨R,ran⟩ := ZF.exists_range_of_setFunction zf pairs sq.2.1 sq.2.2
  obtainₛ W,un := ⟪⋃R⟫
  have smallW : card W θ := by
    have sm := small_range Z big.1.1 len sq.2.1 sq.2.2 ran
    apply ZFC.infinite_union_l pairs Z hw big sm un
    intro U hu
    obtain_dep ⟨i,iu⟩ := (ran U).mp hu
    exact bound i U iu
  obtainₛ H,both := ⟪A ∪ W⟫
  refine ⟨H,fun x => (both x).trans (or_congr Iff.rfl ?_),
    ZF.infinite_union_two_l pairs zf hw big size smallW both⟩
  rw [un x]
  constructor
  · rintro ⟨U,hu,hx⟩
    obtain_dep ⟨i,iu⟩ := (ran U).mp hu
    exact ⟨i,U,iu,hx⟩
  rintro ⟨i,U,iu,hx⟩
  exact ⟨U,(ran U).mpr ⟨i,iu⟩,hx⟩

/-- An increasing internal chain with a stage invariant and
a transition law valid from every earlier stage. -/
structure Tower (A θ δ f : M.Domain) (good : M.Domain → Prop)
    (next : M.Domain → M.Domain → Prop) : Prop where
  sequence : M.IsSequenceOfLength pairs f δ
  size : ∀ i K, ent i K f → card K θ
  seed : ∀ i K, ent i K f → M.MemberSubset A K
  holds : ∀ i K, ent i K f → good K
  grows : ∀ i K, ent i K f → ∀ j, M.mem j i → ∀ H, ent j H f → M.MemberSubset H K ∧ next H K

/-- Only a definable step, not a definable global well-order,
is needed for a chain indexed by any internal ordinal of size ≤ θ. -/
theoremₛ tower (hw : M.IsOmega w) (big : M.IsInfiniteCardinal pairs w θ)
    (size : card A θ) (od : ord δ) (len : card δ θ)
    {n} (φ : BinarySchema n) (ρ : Env M n)
    {good : M.Domain → Prop} {next : M.Domain → M.Domain → Prop}
    (read : ∀ f K, φ.denote ρ f K ↔ card K θ ∧ good K ∧
      ∃ H, Prior_d M A f H ∧ M.MemberSubset H K ∧ next H K)
    (extend : ∀ H, card H θ → ∃ K, card K θ ∧ good K ∧ M.MemberSubset H K ∧ next H K)
    (mono : ∀ H U K, M.MemberSubset H U → next U K → next H K) :
    ∃ f, Tower Z A θ δ f good next := by
  have step i f (hi : M.mem i δ) (run : M.IsRecursiveSequence pairs (φ.denote ρ) f i) :
      ∃ K, φ.denote ρ f K := by
    obtain_dep ⟨H,past,sh⟩ := prior Z hw big size
      (subset_size Z (od.transitive.memberSubset hi) len) run.1 (by
        intro j U ju
        obtain_dep ⟨s,_,ok⟩ := run.2 j ((run.1.2.2 j).mpr ⟨U,ju⟩) U ju
        exact ((read s U).mp ok).1)
    obtain_dep ⟨K,sk,g,sub,h⟩ := extend H sh
    exact ⟨K,(read f K).mpr ⟨sk,g,H,past,sub,h⟩⟩
  obtain_dep ⟨f,sq⟩ := ZFC.transfinite_dependent_choice_l pairs Z hw od φ ρ step
  have row i K (ik : ent i K f) :
      card K θ ∧ M.MemberSubset A K ∧ good K ∧
        ∀ j, M.mem j i → ∀ H, ent j H f → M.MemberSubset H K ∧ next H K := by
    obtain_dep ⟨s,cut,ok⟩ := sq.2 i ((sq.1.2.2 i).mpr ⟨K,ik⟩) K ik
    obtain_dep ⟨sk,g,U,past,sub,h⟩ := (read s K).mp ok
    refine ⟨sk,fun x hx => sub x ((past x).mpr (.inl hx)),g,fun j ji H jh => ?_⟩
    have into : M.MemberSubset H U := fun x hx =>
      (past x).mpr (.inr ⟨j,H,(cut.2 j H).mpr ⟨ji,jh⟩,hx⟩)
    exact ⟨fun x hx => sub x (into x hx),mono H U K into h⟩
  exact ⟨f,sq.1,fun i K h => (row i K h).1,fun i K h => (row i K h).2.1,
    fun i K h => (row i K h).2.2.1,fun i K h => (row i K h).2.2.2⟩

end Submatrix
end InfinitaryCombinatorics.CountableSupport

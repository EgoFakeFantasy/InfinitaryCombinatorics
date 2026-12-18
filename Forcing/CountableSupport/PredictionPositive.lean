import PredictionRandom
import SmallPullback

/-! The measured-factor hypothesis holds on every coded positive family closed under positive binary intersections. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace Guardrail.Prediction
open Matrix Submatrix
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
local_alias "prod" => M.IsCartesianProduct pairs
local_alias "fin" => Finite_d pairs
open FilterZF Stem.Limit
local_alias "mark" => Bounding.Mark_d M
local_alias "key" => Matrix.Triple_d M
local_alias "word" => Stem.Sequence pairs
open Escape
local_alias "says" => Escape.Says_d M
open DiagramCodes InternalRelation
open CantorMass
section
variable (I₀ : kpair_convention_l.Interpretation M)

set_predicate PositiveFamily_d / positiveFamily_m (w T I V) in M using I₀ :=
  ⟪Formula.satisfies_isPowerSet_iff(T,w) ∧ T ∈ I ∧
    (∀ X ∈ I, CantorMass.meas_sat_l(w,T,X) ∧ ¬ CantorMass.null_sat_l(w,T,X)) ∧
    (∀ X ∈ I, ∀ Y ∈ I, entry_sat_l(X,Y,V) ↔ X ⊆ Y) ∧
    ∀ X ∈ I, ∀ Y ∈ I, ∀ U, (∀ x, x ∈ U ↔ x ∈ X ∧ x ∈ Y) →
      ¬ CantorMass.null_sat_l(w,T,U) → U ∈ I⟫

set_predicate PositiveMeet_d / positiveMeet_m (w T I J) in M using I₀ :=
  ⟪J ⊆ I → ∀ X, Intersection_d(T,J,X) → ¬ CantorMass.null_sat_l(w,T,X) → X ∈ I⟫
end

theoremₛ positive_meet (hw : M.IsOmega w) (pos : PositiveFamily_d pairs w T I V)
    (fj : fin w J) : PositiveMeet_d pairs w T I J := by
  let ρ := (((Definable.nilEnv w).push w).push T).push I
  let φ : UnarySchema 3 := {
    code := closedₛ positiveMeet_m (.bound 3) (.bound 2) (.bound 1) .newest }
  have rel J : φ.denote ρ J ↔ PositiveMeet_d pairs w T I J :=
    readₛ positiveMeet_sat_l pairs Z.1 (ρ.push J) (.bound 3) (.bound 2) (.bound 1) .newest
  apply (rel J).mp
  refine ZF.finite_ind_l pairs zf hw φ ρ ?_ ?_ J fj
  · intro A empty
    apply (rel A).mpr
    intro _ X meet _
    have eq := Z.1.eq_of_same_members X T fun x =>
      (meet x).trans ⟨And.left,fun h => ⟨h,fun Y hy => (empty Y hy).elim⟩⟩
    exact eq.symm ▸ pos.2.1
  intro A Y B _ ih ins
  apply (rel B).mpr
  intro sub X meet big
  have hy := sub Y ((ins Y).mpr (.inr rfl))
  have ai : M.MemberSubset A I := fun Z' h => sub Z' ((ins Z').mpr (.inl h))
  obtain_dep ⟨U,m⟩ := intersection Z T A
  have inter x : M.mem x X ↔ M.mem x U ∧ M.mem x Y := by
    rw [meet x,m x]
    refine ⟨fun h => ⟨⟨h.1,fun z hz => h.2 z ((ins z).mpr (.inl hz))⟩,
      h.2 Y ((ins Y).mpr (.inr rfl))⟩,fun h => ⟨h.1.1,?_⟩⟩
    intro z hz
    rcases (ins z).mp hz with a | rfl
    · exact h.1.2 z a
    exact h.2
  have hu := (rel A).mp ih ai U m (fun small =>
    big (null_sub Z small fun x hx => ((inter x).mp hx).1))
  exact pos.2.2.2.2 U hu Y hy X inter big

theoremₛ measured_pullback (hw : M.IsOmega w) (pos : PositiveFamily_d pairs w T I V)
    (pr : Small.Coded_d pairs P Q o A I V T f) : Measured_d pairs w P Q := by
  refine ⟨T,I,f,pos.1,pr.1.1,pos.2.2.1,?_⟩
  intro J ji fj X meet big
  have hx := positive_meet Z hw pos fj ji X meet big
  obtain_dep ⟨z,hz,zx⟩ := pr.1.2.1 X hx
  refine ⟨z,hz,fun q _ Y hy qy => (Small.edge Z pr zx qy).mp ?_⟩
  exact (pos.2.2.2.1 X hx Y (ji Y hy)).mpr fun x tx => ((meet x).mp tx).2 Y hy

end Guardrail.Prediction
end InfinitaryCombinatorics.CountableSupport

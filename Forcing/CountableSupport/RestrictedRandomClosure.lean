import RestrictedRandomBase
import PredictionOverlap

/-! Positive finite intersections form a set of the required size, including the empty intersection. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace Guardrail.Random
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
open Prediction
open InternalRelation
open CantorMass
variable (I₀ : kpair_convention_l.Interpretation M) in
set_predicate Generated_d / generated_m (w T B I) in M using I₀ :=
  ⟪∀ X, X ∈ I ↔ ¬ CantorMass.null_sat_l(w,T,X) ∧
    ∃ J, J ⊆ B ∧ finite_sat_l(w,J) ∧ Prediction.Intersection_d(T,J,X)⟫

theoremₛ generated (hw : M.IsOmega w) (inf : M.IsInfiniteCardinal pairs w μ)
    (size : card B μ) (T : M.Domain) :
    ∃ I, card I μ ∧ Generated_d pairs w T B I := by
  obtain_dep ⟨D,space,sz⟩ := ZF.finite_family_space_l pairs zf hw inf size
  obtainₛ U,py := ⟪𝒫(T)⟫
  obtainₛ f,fn,read := ⟪J ∈ D ↦ X ∈ U | Prediction.Intersection_d(T,J,X)⟫ using pairs
  case total => exact fun J _ => Prediction.intersection Z T J
  case unique =>
    exact fun _ _ X Y a b => Z.1.eq_of_same_members X Y fun t => (a t).trans (b t).symm
  case bound => exact fun _ X _ h => (py X).mpr fun x hx => ((h x).mp hx).1
  obtainₛ R,ran := ⟪ranₛ(f)⟫
  obtainₛ I,cut := ⟪X ∈ R | ¬ CantorMass.null_sat_l(w,T,X)⟫ using pairs
  refine ⟨I,subset_size Z (fun X hx => ((cut X).mp hx).1)
    (small_range Z inf.1.1 sz fn.1 fn.2.1 ran),fun X => (cut X).trans ?_⟩
  constructor
  · rintro ⟨hx,big⟩
    obtain_dep ⟨J,jx⟩ := (ran X).mp hx
    obtain ⟨hj,hit⟩ := (read J X).mp jx
    obtain ⟨sub,fin⟩ := (space J).mp hj
    exact ⟨big,J,sub,fin,hit⟩
  rintro ⟨big,J,sub,fin,hit⟩
  exact ⟨(ran X).mpr ⟨J,(read J X).mpr ⟨(space J).mpr ⟨sub,fin⟩,hit⟩⟩,big⟩

theoremₛ intersect_base (hw : M.IsOmega w) (gen : Generated_d pairs w T B I)
    (hx : M.mem X I) (hy : M.mem Y B) (meet : ∀ x, M.mem x U ↔ M.mem x X ∧ M.mem x Y)
    (pos : ¬ Null_d pairs w T U) : M.mem U I := by
  obtain_dep ⟨_,J,sub,fj,m⟩ := (gen X).mp hx
  obtain_dep ⟨K,ins⟩ := insert_one Z J Y
  refine (gen U).mpr ⟨pos,K,?_,ZF.finite_insert_l pairs zf hw fj ins,?_⟩
  · intro A ha
    rcases (ins A).mp ha with old | rfl
    · exact sub A old
    exact hy
  intro x
  rw [meet x,m x]
  constructor
  · rintro ⟨⟨xt,all⟩,xy⟩
    refine ⟨xt,fun Z' hz => ?_⟩
    rcases (ins Z').mp hz with old | rfl
    · exact all Z' old
    exact xy
  rintro ⟨xt,all⟩
  exact ⟨⟨xt,fun Z' hz => all Z' ((ins Z').mpr (.inl hz))⟩,all Y ((ins Y).mpr (.inr rfl))⟩

end Guardrail.Random
end InfinitaryCombinatorics.CountableSupport

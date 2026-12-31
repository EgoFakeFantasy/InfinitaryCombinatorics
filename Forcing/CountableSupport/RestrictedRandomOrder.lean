import RestrictedRandomClosure
import PreliminaryOrder
import PredictionPositive

/-! The order is literal inclusion on measurable representatives, closed under positive intersections. -/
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
open DiagramCodes InternalRelation
open CantorMass
theoremₛ positive (hw : M.IsOmega w) (py : M.IsPowerSetOf T w)
    (meas : ∀ X, M.mem X B → Meas_d pairs w T X)
    (gen : Generated_d pairs w T B I) :
    ∃ V, PositiveFamily_d pairs w T I V := by
  obtain_dep ⟨V,inc⟩ := DiagramCodes.inclusion Z I
  refine ⟨V,py,?_,?_,inc,?_⟩
  · obtain_dep ⟨o,empty,_⟩ := hw.1.1
    exact (gen T).mpr ⟨CantorMass.proper Z hw py,o,fun X hx => (empty X hx).elim,
      ZF.finite_empty_l pairs zf hw empty,fun x =>
        ⟨fun h => ⟨h,fun X hx => (empty X hx).elim⟩,And.left⟩⟩
  · intro X hx
    obtain_dep ⟨big,J,sub,fj,m⟩ := (gen X).mp hx
    exact ⟨meas_intersection Z hw py (ZF.finite_countable_l pairs zf hw fj)
      (fun Y hy => meas Y (sub Y hy)) m,big⟩
  intro X hx Y hy U meet pos
  obtain_dep ⟨_,J,jb,fj,l⟩ := (gen X).mp hx
  obtain_dep ⟨_,K,kb,fk,r⟩ := (gen Y).mp hy
  obtainₛ A,un := ⟪J ∪ K⟫
  refine (gen U).mpr ⟨pos,A,fun t h => ((un t).mp h).elim (jb t) (kb t),
    ZF.finite_union_l pairs zf hw fj fk un,?_⟩
  intro x
  rw [meet x,l x,r x]
  exact ⟨fun h => ⟨h.1.1,fun t ht => ((un t).mp ht).elim (h.1.2 t) (h.2.2 t)⟩,
    fun h => ⟨⟨h.1,fun t ht => h.2 t ((un t).mpr (.inl ht))⟩,
      h.1,fun t ht => h.2 t ((un t).mpr (.inr ht))⟩⟩

section
variable (M : Structure.{u})

set_predicate FixedPrefix_d / fixedPrefix_m (n Y) in M :=
  ⟪∀ x ∈ Y, ∀ y ∈ Y, CantorMass.agree_sat_l(n,x,y)⟫

set_predicate Decides_d / decides_m (w I V) in M :=
  ⟪∀ n ∈ w, ∀ X ∈ I, ∃ Y ∈ I, entry_sat_l(Y,X,V) ∧ FixedPrefix_d(n,Y)⟫
end

section
variable (I₀ : kpair_convention_l.Interpretation M)

set_predicate Avoids_d / avoids_m (w E f Y) in M using I₀ :=
  ⟪∃ k ∈ w, ∀ x ∈ Y, ∀ i ∈ w, i ∉ k → ∀ v, entry_sat_l(i,v,f) →
    ¬ RandomCode.lit_sat_l(E,i,v,x)⟫

set_predicate Order_d / restricted_m (w E S I V T) in M using I₀ :=
  ⟪Prediction.PositiveFamily_d(w,T,I,V) ∧ Decides_d(w,I,V) ∧
    ∀ f ∈ S, ∀ X ∈ I, ∃ Y ∈ I, entry_sat_l(Y,X,V) ∧ Avoids_d(w,E,f,Y)⟫
end

end Guardrail.Random
end InfinitaryCombinatorics.CountableSupport

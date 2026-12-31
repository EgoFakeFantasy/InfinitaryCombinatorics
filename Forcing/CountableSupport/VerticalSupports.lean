import VerticalSets
import MatrixSources

/-! Bounding vertical supports by an arbitrary infinite ground cardinal. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace Matrix
open YesMetaZFC.SetTheory.Internal
variable {w A B C D E F G H I J K L P Q R S T U V W X Y Z' t r s u v p q x y z a b c d e f g h k l m n i j α β γ δ ν N χ o ω μ θ ψ ρ σ τ η ι ε ξ ζ : M.Domain}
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

theoremₛ short_iff (ht : M.IsHartogsNumber pairs θ μ) (om : ord μ) :
    Short_d pairs θ A ↔ card A μ := by
  constructor
  · rintro ⟨k,hk,u,hu⟩
    obtain_dep ⟨v,hv⟩ := (ht.2 k (ht.1.mem hk)).mp hk
    exact ZF.exists_compositionInjection zf pairs hu hv
  exact fun h => ⟨μ,(ht.2 μ om).mpr (ZF.exists_inclusionInjection zf pairs (fun _ h => h)),h⟩

theoremₛ singleton_small (hw : M.IsOmega w) (inf : M.IsInfiniteCardinal pairs w μ)
    (z : M.Domain) : ∃ U, (∀ v, M.mem v U ↔ v = z) ∧ card U μ := by
  obtainₛ U,law := ⟪{z,z}⟫
  obtainₛ e,empty := ⟪∅[M]⟫
  have one v : M.mem v U ↔ v = z := (law v).trans ⟨fun h => h.elim id id,Or.inl⟩
  have fin := ZF.finite_insert_l pairs zf hw (ZF.finite_empty_l pairs zf hw empty)
    (a := z) (Y := U) fun v => (one v).trans ⟨Or.inr,fun h => h.resolve_left (empty v)⟩
  obtain_dep ⟨u,hu⟩ := ZF.finite_countable_l pairs zf hw fin
  obtain_dep ⟨v,hv⟩ := inf.2
  exact ⟨U,one,ZF.exists_compositionInjection zf pairs hu hv⟩

variable (I : kpair_convention_l.Interpretation M) in
set_predicate Supports_d / supports_m (μ S Y) in M using I :=
  ⟪∀ U, U ∈ Y ↔ U ⊆ S ∧ Formula.satisfies_cardinalLessOrEqual_iff(U,μ)⟫

/-- Use all subplans of size at most μ. This family is
less-than-μ⁺-directed, also when μ is singular. -/
theoremₛ supports (hw : M.IsOmega w) (inf : M.IsInfiniteCardinal pairs w μ)
    (ht : M.IsHartogsNumber pairs θ μ) (pow : M.IsPowerSetOf X S) :
    ∃ Y, Supports_d pairs μ S Y ∧ Cover_d M S X Y ∧ Directed_d pairs θ Y := by
  obtainₛ Y,cut := ⟪U ∈ X | Formula.satisfies_cardinalLessOrEqual_iff(U,μ)⟫ using pairs
  have supp : Supports_d pairs μ S Y := fun U => (cut U).trans (and_congr (pow U) Iff.rfl)
  refine ⟨Y,supp,⟨?_,fun U hu => ((cut U).mp hu).1,fun U hu => ((supp U).mp hu).1,?_,?_⟩,?_⟩
  · obtainₛ e,empty := ⟪∅[M]⟫
    have sub (A : M.Domain) : M.MemberSubset e A := fun x hx => (empty x hx).elim
    exact ⟨e,(supp e).mpr ⟨sub S,ZF.exists_inclusionInjection zf pairs (sub μ)⟩⟩
  · intro U hu V hv
    obtain ⟨us,a⟩ := (supp U).mp hu
    obtain ⟨vs,c⟩ := (supp V).mp hv
    obtainₛ W,un := ⟪U ∪ V⟫
    refine ⟨W,(supp W).mpr ⟨fun x hx => ((un x).mp hx).elim (us x) (vs x),
      ZF.infinite_union_two_l pairs zf hw inf a c un⟩,
      fun x hx => (un x).mpr (.inl hx),fun x hx => (un x).mpr (.inr hx)⟩
  · intro z hz
    obtain_dep ⟨U,one,size⟩ := singleton_small Z hw inf z
    exact ⟨U,(supp U).mpr ⟨fun v hv => ((one v).mp hv).symm ▸ hz,size⟩,(one z).mpr rfl⟩
  intro H sub short
  have size := (short_iff Z ht inf.1.1).mp short
  obtainₛ W,un := ⟪⋃H⟫
  refine ⟨W,(supp W).mpr ⟨?_,ZFC.infinite_union_l pairs Z hw inf size un
    (fun U hu => ((supp U).mp (sub U hu)).2)⟩,fun U hu x hx => (un x).mpr ⟨U,hu,hx⟩⟩
  intro x hx
  obtain_dep ⟨U,hu,xu⟩ := (un x).mp hx
  exact ((supp U).mp (sub U hu)).1 x xu

theoremₛ active_of_executed (Y : M.Domain) (exec : Executed_d pairs w b δ L) : Active_d M δ b Y L :=
  fun U _ H K c => (exec U H K c).1

end Matrix
end InfinitaryCombinatorics.CountableSupport

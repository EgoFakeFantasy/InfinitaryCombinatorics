import HullPromotion

/-! Adding one bound per order in a family of directed orders. -/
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
variable (I : kpair_convention_l.Interpretation M) in
set_predicate Strong_d / strong_m (θ D E) in M using I :=
  ⟪∀ A, A ⊆ D → Formula.satisfies_cardinalLessOrEqual_iff(A,θ) →
    ∃ j ∈ D, ∀ i ∈ A, entry_sat_l(i,j,E)⟫

variable (I : kpair_convention_l.Interpretation M) in
set_predicate Orders_d / orders_m (θ J) in M using I :=
  ⟪Formula.satisfies_cardinalLessOrEqual_iff(J,θ) ∧
    ∀ D E, entry_sat_l(D,E,J) → Strong_d(θ,D,E)⟫

section
variable (M : Structure.{u})

set_predicate High_d / high_m (D E H y) in M :=
  ⟪y ∈ D ∧ ∀ i ∈ D, i ∈ H → entry_sat_l(i,y,E)⟫

set_predicate Jump_d / jump_m (J H K) in M :=
  ⟪∀ D E, entry_sat_l(D,E,J) → ∃ y ∈ K, High_d(D,E,H,y)⟫

set_predicate Reserve_d / reserve_m (J H K) in M :=
  ⟪∀ D E, entry_sat_l(D,E,J) → (∃ y, High_d(D,E,H,y)) → ∃ y ∈ K, High_d(D,E,H,y)⟫

set_predicate Request_d / request_m (H z y) in M :=
  ⟪∀ D E, kpair_sat_l(z,D,E) → (∃ v, High_d(D,E,H,v)) → High_d(D,E,H,y)⟫
end

/-- Choose a bound whenever one exists. The family J can
include orders of many different directedness degrees. -/
theoremₛ reserve (big : M.IsCardinal pairs θ) (size : card J θ) (H : M.Domain) :
    ∃ K, card K θ ∧ Reserve_d M J H K := by
  let ρ := (Definable.nilEnv H).push H
  let φ : BinarySchema 1 := {
    code := closedₛ request_m (.bound 2) (.bound 1) .newest }
  have rel z y : φ.denote ρ z y ↔ Request_d M H z y :=
    readₛ request_sat_l M Z.1 ((ρ.push z).push y)
      (.bound 2) (.bound 1) .newest
  obtain_dep ⟨_,g,fn,pick⟩ := ZFC.collect_choice_l pairs Z φ ρ J (by
    intro z hz
    by_cases h : ∃ D E, KPair_d M z D E
    · obtain_dep ⟨D,E,key⟩ := h
      by_cases sol : ∃ y, High_d M D E H y
      · obtain_dep ⟨y,high⟩ := sol
        refine ⟨y,(rel z y).mpr ?_⟩
        intro X R tag _
        obtain ⟨rfl,rfl⟩ := kpair_injective_l M tag key
        exact high
      refine ⟨H,(rel z H).mpr ?_⟩
      intro X R tag yes
      obtain ⟨rfl,rfl⟩ := kpair_injective_l M tag key
      exact (sol yes).elim
    exact ⟨H,(rel z H).mpr (fun D E tag => (h ⟨D,E,tag⟩).elim)⟩)
  obtainₛ K,ran := ⟪ranₛ(g)⟫
  refine ⟨K,small_range Z big.1 size fn.1 fn.2.1 ran,?_⟩
  rintro D E ⟨z,key,hz⟩ yes
  obtain_dep ⟨y,_,zy⟩ := fn.2.2 z hz
  exact ⟨y,(ran y).mpr ⟨z,zy⟩,(rel z y).mp (pick z y zy) D E key yes⟩

theoremₛ jump (big : M.IsCardinal pairs θ)
    (orders : Orders_d pairs θ J) (size : card H θ) :
    ∃ K, card K θ ∧ Jump_d M J H K := by
  obtain_dep ⟨K,sk,ok⟩ := reserve Z big orders.1 H
  refine ⟨K,sk,fun D E de => ok D E de ?_⟩
  obtain_dep ⟨B,tr⟩ := trace Z D H
  obtain_dep ⟨y,hy,high⟩ := orders.2 D E de B (fun x hx => ((tr x).mp hx).1)
    (subset_size Z (fun x hx => ((tr x).mp hx).2) size)
  exact ⟨y,hy,fun i hi h => high i ((tr i).mpr ⟨hi,h⟩)⟩

end Submatrix
end InfinitaryCombinatorics.CountableSupport

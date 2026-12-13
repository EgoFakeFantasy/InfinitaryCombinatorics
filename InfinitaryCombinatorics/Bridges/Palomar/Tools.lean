/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
Adapted for Lean 4.30 and arbitrary universes. Only the shared tools
from PairErdosRadoGeneral are used. See docs/Partition.md.
-/
import Mathlib.SetTheory.Cardinal.Aleph
import Mathlib.SetTheory.Cardinal.Pigeonhole
import Mathlib.SetTheory.Cardinal.Regular
import Mathlib.Order.InitialSeg
import Mathlib.Data.Fin.VecNotation

universe u

namespace InfinitaryCombinatorics.Palomar.Tools

/-! ### Generic toolbox (no `κ`): `pairEmbed`, pigeonhole, embeddings, order isos -/

section Toolbox

/-- Pair embedding: from an ordered pair `a < b` in a linearly-ordered
type, produce the canonical `Fin 2 ↪o α`. -/
noncomputable def pairEmbed {α : Type*} [LinearOrder α]
    {a b : α} (h : a < b) : Fin 2 ↪o α :=
  OrderEmbedding.ofStrictMono ![a, b] (by
    intro p q hpq
    match p, q, hpq with
    | ⟨0, _⟩, ⟨1, _⟩, _ => simpa using h
    | ⟨0, _⟩, ⟨0, _⟩, hp => exact absurd hp (lt_irrefl _)
    | ⟨1, _⟩, ⟨1, _⟩, hp => exact absurd hp (lt_irrefl _)
    | ⟨1, _⟩, ⟨0, _⟩, hp =>
      have hval : (1 : ℕ) < 0 := hp
      exact absurd hval (by omega))

/-- Path-counting pigeonhole. A function out of a set of cardinality `≥ succ μ` into a
codomain of cardinality `≤ μ` (with `μ ≥ ℵ_0`) has some fiber of cardinality `≥ succ μ`.

Routes through `Cardinal.infinite_pigeonhole_card` with parameter `θ := succ μ`. The
regularity of `succ μ` (successor cardinals are regular) supplies the cofinality
hypothesis. -/
theorem exists_large_fiber_of_small_codomain
    {α β : Type u} {μ : Cardinal.{u}}
    (hμ : Cardinal.aleph0 ≤ μ)
    (hα : Cardinal.mk α ≥ Order.succ μ)
    (hβ : Cardinal.mk β ≤ μ)
    (f : α → β) :
    ∃ b : β, Order.succ μ ≤ Cardinal.mk (f ⁻¹' {b}) := by
  have hReg : (Order.succ μ).IsRegular := Cardinal.isRegular_succ hμ
  have hθ_le_α : Order.succ μ ≤ Cardinal.mk α := hα
  have hθ_ge_aleph0 : Cardinal.aleph0 ≤ Order.succ μ :=
    hμ.trans (Order.le_succ μ)
  -- `#β ≤ μ < succ μ = (succ μ).ord.cof`.
  have hcof : Cardinal.mk β < (Order.succ μ).ord.cof := by
    rw [hReg.cof_ord]
    exact hβ.trans_lt (Order.lt_succ_of_le le_rfl)
  exact Cardinal.infinite_pigeonhole_card f (Order.succ μ)
    hθ_le_α hθ_ge_aleph0 hcof

/-- Project-local replacement for the deprecated `Ordinal.initialSegToType` (deprecated in
favor of `Ordinal.type_le_iff`, from which this is extracted): the initial segment
embedding of `α.ToType` into `β.ToType` from `α ≤ β`. -/
noncomputable def initialSegOfLe {α β : Ordinal.{u}} (h : α ≤ β) : α.ToType ≤i β.ToType := by
  apply Classical.choice (Ordinal.type_le_iff.mp _)
  rwa [Ordinal.type_toType, Ordinal.type_toType]

/-- A well-ordered source of cardinality at least `c` admits an order-embedding from the
initial-ordinal well-order of cardinality `c`. Used by the abstract-source wrapper
`pairErdosRado_general_of_large` to pull the coloring back to `Source κ`. -/
theorem exists_ordToType_embedding_of_card_ge
    {I : Type u} [LinearOrder I] [WellFoundedLT I]
    {c : Cardinal} (hI : Cardinal.mk I ≥ c) :
    Nonempty (c.ord.ToType ↪o I) := by
  -- `β := type (<_I) : Ordinal`.  `β.card = #I ≥ c`, hence `c.ord ≤ β`.
  set β : Ordinal := Ordinal.type (· < · : I → I → Prop) with hβ
  have hβ_card : β.card = Cardinal.mk I := Ordinal.card_type (· < ·)
  have hord_le : c.ord ≤ β := by
    rw [Cardinal.ord_le, hβ_card]; exact hI
  -- Initial-segment embedding `c.ord.ToType ≤i β.ToType`.
  have seg : c.ord.ToType ≤i β.ToType := initialSegOfLe hord_le
  -- `β.ToType` ≃o `I` via `type_toType β = β = type (<_I)`.
  have htype : @Ordinal.type β.ToType (· < ·) _ =
      @Ordinal.type I (· < ·) _ := by
    rw [Ordinal.type_toType]
  have hiso : Nonempty
      ((· < · : β.ToType → β.ToType → Prop) ≃r (· < · : I → I → Prop)) :=
    Ordinal.type_eq.mp htype
  obtain ⟨r⟩ := hiso
  exact ⟨seg.toOrderEmbedding.trans (OrderIso.ofRelIsoLT r).toOrderEmbedding⟩

/-- Any subset of `c.ord.ToType` of cardinality at least `c` is order-isomorphic to
`c.ord.ToType` (the generalization of the legacy `ℵ_1`-subset-of-`ω_1` lemma).

Proof outline: the subset's order type `β` satisfies `β ≤ c.ord` (suborder) and
`β.card ≥ c`; since `c.ord` is the *least* ordinal of cardinality `c`, any `β < c.ord`
would force `β.card < c` (`Cardinal.lt_ord`), a contradiction. So `β = c.ord`, giving a
`RelIso` transported to an `OrderIso`. -/
theorem ordIso_ordToType_of_card_ge {c : Cardinal.{u}}
    {S : Set c.ord.ToType}
    (hS : Cardinal.mk S ≥ c) :
    Nonempty (S ≃o c.ord.ToType) := by
  have : IsWellOrder S (· < ·) := inferInstance
  set β : Ordinal.{u} := @Ordinal.type S (· < ·) _ with hβ
  -- The inclusion `S ↪o c.ord.ToType`.
  let incl : S ↪o c.ord.ToType := OrderEmbedding.subtype _
  -- `β ≤ c.ord`.
  have hβ_le : β ≤ c.ord := by
    have : @Ordinal.type c.ord.ToType (· < ·) _ = c.ord := Ordinal.type_toType _
    rw [← this]
    exact Ordinal.type_le_iff'.mpr ⟨incl.ltEmbedding⟩
  -- `β.card = #S ≥ c`.
  have hβ_card : β.card = Cardinal.mk S := Ordinal.card_type (· < ·)
  have hβ_card_ge : c ≤ β.card := hβ_card ▸ hS
  -- `β ≥ c.ord`: if `β < c.ord`, then `β.card < c`, contradicting the above.
  have hβ_ge : c.ord ≤ β := by
    by_contra hne
    push Not at hne
    have : β.card < c := Cardinal.lt_ord.mp hne
    exact absurd hβ_card_ge (not_le.mpr this)
  have hβ_eq : β = c.ord := le_antisymm hβ_le hβ_ge
  -- So `type (<_S) = type (<_{c.ord.ToType})`, giving a `RelIso`.
  have htype : @Ordinal.type S (· < ·) _ =
      @Ordinal.type c.ord.ToType (· < ·) _ := by
    show β = _; rw [hβ_eq, Ordinal.type_toType]
  obtain ⟨r⟩ := (Ordinal.type_eq.mp htype :
    Nonempty ((· < · : S → S → Prop) ≃r
      (· < · : c.ord.ToType → c.ord.ToType → Prop)))
  exact ⟨OrderIso.ofRelIsoLT r⟩

/-- Composition of `initialSegOfLe` via `InitialSeg.eq` uniqueness on well-orders.
Two initial segments from `α.ToType` to `γ.ToType` (both well-ordered) agree
pointwise.  (Shared with `EndHomogeneous`, which previously carried a private copy.) -/
lemma initialSegOfLe_compose
    {α β γ : Ordinal.{u}} (h_αβ : α ≤ β) (h_βγ : β ≤ γ) (x : α.ToType) :
    haveI : IsWellOrder α.ToType (· < ·) := isWellOrder_lt
    haveI : IsWellOrder β.ToType (· < ·) := isWellOrder_lt
    haveI : IsWellOrder γ.ToType (· < ·) := isWellOrder_lt
    (initialSegOfLe h_βγ).toOrderEmbedding
        ((initialSegOfLe h_αβ).toOrderEmbedding x) =
      (initialSegOfLe (h_αβ.trans h_βγ)).toOrderEmbedding x := by
  have : IsWellOrder γ.ToType (· < ·) := isWellOrder_lt
  rw [InitialSeg.toOrderEmbedding_apply, InitialSeg.toOrderEmbedding_apply,
      InitialSeg.toOrderEmbedding_apply,
      ← InitialSeg.trans_apply (initialSegOfLe h_αβ)
        (initialSegOfLe h_βγ) x]
  exact ((initialSegOfLe h_αβ).trans
    (initialSegOfLe h_βγ)).eq
    (initialSegOfLe (h_αβ.trans h_βγ)) x

end Toolbox

/-! ### Cardinal helpers: all the `κ`-arithmetic the EHMR port consumes -/

section CardinalHelpers

/-- **Pair-ER source at color bound `κ`.** The initial ordinal of the regular successor
cardinal `succ (2 ^ κ)`, viewed as a linearly-ordered `Type u`. All pair-Erdős–Rado
recursion happens inside `Source κ`; the specialization `κ = ℵ₀` recovers the legacy
`PairERSource` (since `2 ^ ℵ₀ = ℶ_1`). -/
abbrev Source (κ : Cardinal.{u}) : Type u :=
  (Order.succ ((2 : Cardinal.{u}) ^ κ)).ord.ToType

/-- Cardinality of the source: `#(Source κ) = succ (2 ^ κ)`. -/
lemma mk_source (κ : Cardinal.{u}) :
    Cardinal.mk (Source κ) = Order.succ ((2 : Cardinal.{u}) ^ κ) :=
  Cardinal.mk_ord_toType _

instance (κ : Cardinal.{u}) : Nonempty (Source κ) :=
  Ordinal.nonempty_toType_iff.mpr fun h =>
    Cardinal.succ_ne_zero _ (Cardinal.ord_eq_zero.mp h)

/-- `2 ^ κ ≠ 0` (needed for `power_le_power_left` monotonicity). -/
lemma two_power_ne_zero (κ : Cardinal.{u}) : (2 : Cardinal.{u}) ^ κ ≠ 0 :=
  Cardinal.power_ne_zero κ two_ne_zero

/-- `succ κ ≤ 2 ^ κ` — Cantor plus successor minimality; holds for every `κ`. -/
lemma succ_le_two_power (κ : Cardinal.{u}) :
    Order.succ κ ≤ 2 ^ κ :=
  Order.succ_le_of_lt (Cardinal.cantor κ)

variable {κ : Cardinal.{u}}

/-- `ℵ_0 ≤ 2 ^ κ` for infinite `κ` (via Cantor). -/
lemma aleph0_le_two_power (hκ : Cardinal.aleph0 ≤ κ) :
    Cardinal.aleph0 ≤ (2 : Cardinal.{u}) ^ κ :=
  hκ.trans (Cardinal.cantor κ).le

/-- `ℵ_0 ≤ succ (2 ^ κ)` for infinite `κ`. -/
lemma aleph0_le_succ_two_power (hκ : Cardinal.aleph0 ≤ κ) :
    Cardinal.aleph0 ≤ Order.succ ((2 : Cardinal.{u}) ^ κ) :=
  (aleph0_le_two_power hκ).trans (Order.le_succ _)

/-- `ℵ_0 ≤ succ κ` for infinite `κ`. -/
lemma aleph0_le_succ_self (hκ : Cardinal.aleph0 ≤ κ) :
    Cardinal.aleph0 ≤ Order.succ κ :=
  hκ.trans (Order.le_succ κ)

/-- Ordinals below `(succ κ).ord` have `ToType` of cardinality `≤ κ` (the generalization
of "ordinals below `ω_1` are countable"). -/
theorem toType_card_le_of_lt_succ_ord {α : Ordinal.{u}}
    (hα : α < (Order.succ κ).ord) :
    Cardinal.mk α.ToType ≤ κ := by
  rw [Cardinal.mk_toType]
  exact Order.lt_succ_iff.mp (Cardinal.lt_ord.mp hα)

/-- `(succ κ).ord` is closed under ordinal successor for infinite `κ` (it is a limit
ordinal, being the initial ordinal of an uncountable-cofinality cardinal). -/
theorem succ_lt_ord_of_lt (hκ : Cardinal.aleph0 ≤ κ) {δ : Ordinal.{u}}
    (hδ : δ < (Order.succ κ).ord) :
    Order.succ δ < (Order.succ κ).ord :=
  (Cardinal.isSuccLimit_ord (aleph0_le_succ_self hκ)).succ_lt hδ

/-- **Node-count bound.** For `β < (succ κ).ord` and `#C ≤ κ`, the level of
recorded-color sequences has at most `2 ^ κ` nodes:
`#(β.ToType → C) = #C ^ #β.ToType ≤ (2 ^ κ) ^ κ = 2 ^ (κ * κ) = 2 ^ κ`. -/
theorem mk_node_le {C : Type u} (hκ : Cardinal.aleph0 ≤ κ)
    (hC : Cardinal.mk C ≤ κ) {β : Ordinal.{u}}
    (hβ : β < (Order.succ κ).ord) :
    Cardinal.mk (β.ToType → C) ≤ 2 ^ κ :=
  calc Cardinal.mk (β.ToType → C)
      = Cardinal.mk C ^ Cardinal.mk β.ToType := (Cardinal.power_def C β.ToType).symm
    _ ≤ ((2 : Cardinal.{u}) ^ κ) ^ Cardinal.mk β.ToType :=
        Cardinal.power_le_power_right (hC.trans (Cardinal.cantor κ).le)
    _ ≤ ((2 : Cardinal.{u}) ^ κ) ^ κ :=
        Cardinal.power_le_power_left (two_power_ne_zero κ)
          (toType_card_le_of_lt_succ_ord hβ)
    _ = (2 : Cardinal.{u}) ^ (κ * κ) := Cardinal.power_mul.symm
    _ = (2 : Cardinal.{u}) ^ κ := by rw [Cardinal.mul_eq_self hκ]

/-- **Counting-core product.** `succ κ * 2 ^ κ = 2 ^ κ` for infinite `κ`
(the generalization of `ℵ_1 * ℶ_1 = ℶ_1`). -/
theorem succ_mul_two_power (hκ : Cardinal.aleph0 ≤ κ) :
    Order.succ κ * (2 : Cardinal.{u}) ^ κ = 2 ^ κ := by
  rw [Cardinal.mul_eq_max (aleph0_le_succ_self hκ) (aleph0_le_two_power hκ)]
  exact max_eq_right (succ_le_two_power κ)

/-- Any coloring on `Source κ` witnesses `Nonempty C`: the source is nontrivial
(`#(Source κ) = succ (2 ^ κ) ≥ 2`), so it contains a strict pair, whose color inhabits
`C`. Supplies the junk value the coverage `y`-path needs. -/
theorem nonempty_color {C : Type u} (cR : (Fin 2 ↪o Source κ) → C) :
    Nonempty C := by
  have hnontriv : Nontrivial (Source κ) := by
    rw [← Cardinal.one_lt_iff_nontrivial, mk_source]
    exact Order.lt_succ_iff.mpr (Cardinal.one_le_iff_ne_zero.mpr (two_power_ne_zero κ))
  obtain ⟨a, b, hab⟩ := hnontriv
  rcases lt_or_gt_of_ne hab with h | h
  · exact ⟨cR (pairEmbed h)⟩
  · exact ⟨cR (pairEmbed h)⟩

end CardinalHelpers
end InfinitaryCombinatorics.Palomar.Tools

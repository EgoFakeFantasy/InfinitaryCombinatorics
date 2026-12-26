import InfinitaryCombinatorics.InnerModel.Guessing.LadderSentence
import InfinitaryCombinatorics.InnerModel.Guessing.NativeLocal
import InfinitaryCombinatorics.Constructible.GraphUniverse.Functions

/-! # The exact arithmetic in the full graph universe

Both power sets and function spaces are read through presentations
onto the full collection, with no restriction to named functions.
-/

noncomputable section
namespace InfinitaryCombinatorics.DoddJensen.Guessing
open Set Cardinal
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.Model.SmallGraph
open InfinitaryCombinatorics.Jensen InfinitaryCombinatorics.Constructible
open InfinitaryCombinatorics.Jensen.Square
open InfinitaryCombinatorics.Constructible.Universe
universe u
open Ordinal PcfProject YesMetaZFC.SetTheory.Ideal
open ShelahGuessing
variable {μ κ θ χ : Cardinal.{u}} {α : Ordinal.{u}}

theorem smallContinuum_iff :
    SmallContinuum (pairs zf) (ordinals.val (ℵ₀ : Cardinal.{u}).ord) (ordinals.val μ.ord) ↔
      2 ^ (ℵ₀ : Cardinal.{u}) < μ := by
  constructor
  · rintro ⟨P,pow,h⟩
    simpa only [mk_set,mk_ord_toType] using (below_size_iff (Presents.powerset pow) μ).mp h
  intro h
  obtain ⟨P,pow⟩ := ZF.exists_powerSet zf (ordinals.val (ℵ₀ : Cardinal.{u}).ord)
  exact ⟨P,pow,(below_size_iff (Presents.powerset pow) μ).mpr
    (by simpa only [mk_set,mk_ord_toType] using h)⟩

theorem countablePowers_iff :
    CountablePowers (pairs zf) (ordinals.val (ℵ₀ : Cardinal.{u}).ord)
      (ordinals.val θ.ord) (ordinals.val μ.ord) ↔
      μ ^ (ℵ₀ : Cardinal.{u}) = μ ∧ θ ^ (ℵ₀ : Cardinal.{u}) < μ := by
  have read F G
      (f : V.IsFunctionSpace (pairs zf) F (ordinals.val (ℵ₀ : Cardinal.{u}).ord)
        (ordinals.val μ.ord))
      (g : V.IsFunctionSpace (pairs zf) G (ordinals.val (ℵ₀ : Cardinal.{u}).ord)
        (ordinals.val θ.ord)) :
      V.Equinumerous (pairs zf) F (ordinals.val μ.ord) ∧ Below (pairs zf) G (ordinals.val μ.ord) ↔
        μ ^ (ℵ₀ : Cardinal.{u}) = μ ∧ θ ^ (ℵ₀ : Cardinal.{u}) < μ := by
    let a := Presents.ordinal (ℵ₀ : Cardinal.{u}).ord
    rw [(a.maps (Presents.ordinal _) f).equinumerous_iff (Presents.ordinal _),
      below_size_iff (a.maps (Presents.ordinal _) g) μ]
    simp only [mk_arrow,Cardinal.lift_id,mk_ord_toType]
  constructor
  · rintro ⟨F,G,f,g,h⟩
    exact (read F G f g).mp h
  intro h
  obtain ⟨F,f⟩ := ZF.exists_functionSpace zf (pairs zf)
    (ordinals.val (ℵ₀ : Cardinal.{u}).ord) (ordinals.val μ.ord)
  obtain ⟨G,g⟩ := ZF.exists_functionSpace zf (pairs zf)
    (ordinals.val (ℵ₀ : Cardinal.{u}).ord) (ordinals.val θ.ord)
  exact ⟨F,G,f,g,(read F G f g).mpr h⟩

theorem power_equi_iff {P : V.{u}.Domain} (pow : V.IsPowerSetOf P (ordinals.val κ.ord)) :
    V.Equinumerous (pairs zf) P (ordinals.val θ.ord) ↔ 2 ^ κ = θ := by
  rw [(Presents.powerset pow).equinumerous_iff (Presents.ordinal _),mk_set,mk_ord_toType,mk_ord_toType]

theorem gch_native_iff :
    V.{u}.SatisfiesSentence (gch_sentence_l kpair_convention_l) ↔
      ∀ κ : Cardinal.{u}, ℵ₀ ≤ κ → 2 ^ κ = Order.succ κ := by
  rw [gch_iff zf]
  constructor
  · intro h κ inf
    obtain ⟨P,pow⟩ := ZF.exists_powerSet zf (ordinals.val κ.ord)
    exact (power_equi_iff pow).mp (h _ _ P _ graph_omega (omega_infinite_iff.mpr inf) pow (hartogs κ))
  intro h w c P t hw inf pow next
  obtain rfl := hw.eq_l zf.1 graph_omega
  obtain ⟨κ,rfl⟩ := initial inf.1
  obtain rfl := unique_hartogs next (hartogs κ)
  exact (power_equi_iff pow).mpr (h κ (omega_infinite_iff.mp inf))

theorem zfc_gch_native_iff :
    V.{u}.Models (ZFC_GCH kpair_convention_l) ↔
      ∀ κ : Cardinal.{u}, ℵ₀ ≤ κ → 2 ^ κ = Order.succ κ := by
  rw [← gch_native_iff]
  constructor
  · exact fun h => h.2 _ (.inr rfl)
  intro h
  refine ⟨zf.1,?_⟩
  rintro s (hs | rfl)
  · exact sg_project_zfc.2 s hs
  exact h

end InfinitaryCombinatorics.DoddJensen.Guessing

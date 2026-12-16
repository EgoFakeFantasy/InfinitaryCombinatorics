import InfinitaryCombinatorics.PCF.MenuGlobal
import InfinitaryCombinatorics.PCF.NormalBlocks
import InfinitaryCombinatorics.PCF.LawProfileChoice
import InfinitaryCombinatorics.PCF.ReflectingSiteLaw

/-!
# Compactness tests for true cofinality on arbitrary closed families of laws
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k b : Point δ → Cardinal.{u}}
  {C E H S T X Y D Z : Set (Point δ)} {J U V : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {a m n r d : ℕ}
  {i p j : Point δ} {P Q : Point δ → Set (Ideal (Point δ))}
  {𝒜 : Set (Ideal (Point δ))}

/-- One row to be scored; it does not have to be the terminal. -/
structure ClubReading (b : Point δ → Cardinal.{u}) : Prop where
  regular : ∀ j, (b j).IsRegular
  prog : ∀ j, #(Point δ) < b j

theorem ClubReading.realize (h : ClubReading b) (hu : U.IsUltrafilterDual) :
    ∃ τ : Cardinal.{u}, τ.IsRegular ∧ HasTrueCofinality (frame b U) (length τ) :=
  ultra_tcf_indexed h.regular hu

theorem ClubReading.closed (h : ClubReading b) (hc : LawCluster 𝒜 U)
    (hv : ∀ V ∈ 𝒜, V.IsUltrafilterDual)
    (ht : ∀ V ∈ 𝒜, HasTrueCofinality (frame b V) (length τ)) :
    HasTrueCofinality (frame b U) (length τ) := by
  obtain ⟨B,hB⟩ := jech_9_5 h.regular h.prog
  apply (hB.readout_iff h.regular h.prog h.prog hc.ultra.1 id).mpr
  have hw (V) (hm : V ∈ 𝒜) :=
    (hB.readout_iff h.regular h.prog h.prog (hv V hm).1 id).mp (ht V hm)
  exact ⟨hc.retain fun V hm => (hw V hm).1,
    fun _ h' => hc.retain fun V hm => (hw V hm).2 _ h'⟩

theorem ClubReading.closed_above (h : ClubReading b) (hc : LawCluster 𝒜 U)
    (hv : ∀ V ∈ 𝒜, V.IsUltrafilterDual)
    (he : ∀ V ∈ 𝒜, ∃ ρ, ν ≤ ρ ∧ HasTrueCofinality (frame b V) (length ρ))
    (ht : HasTrueCofinality (frame b U) (length τ)) : ν ≤ τ := by
  by_contra! hlt
  obtain ⟨B,hB⟩ := jech_9_5 h.regular h.prog
  have hm := (hB.readout_iff h.regular h.prog h.prog hc.ultra.1 id).mp ht
  have hx : U.Eventually fun j => j ∉ B τ := by
    apply hc.retain
    intro V hV
    obtain ⟨ρ,hr,ht'⟩ := he V hV
    exact ((hB.readout_iff h.regular h.prog h.prog (hv V hV).1 id).mp ht').2 _ (hlt.trans_le hr)
  exact hc.ultra.1.not_eventually_of_forall_not (fun _ h' => h'.2 h'.1) (U.eventually_and hm.1 hx)

end InfinitaryCombinatorics.PCF

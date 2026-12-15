import InfinitaryCombinatorics.PCF.CrossRowPacket

/-!
# Exhausting a club by increasing stationary traces

A single threshold on an entire club is not available. Instead
use countably many overlapping levels of one generator system.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i : Point δ} {C E T : Set (Point δ)} {U : Ideal (Point δ)}
  {B : Cardinal.{u} → Set (Point δ × ℕ)} {d e : ℕ} {D : Set (Point δ)}
  {P : ℕ → Set (Point δ)} {r : ℕ → ℕ}

structure TraceTerrace (k : Point δ → Cardinal.{u}) (μ : Cardinal.{u})
    (B : Cardinal.{u} → Set (Point δ × ℕ)) (C : Set (Point δ))
    (P : ℕ → Set (Point δ)) (r : ℕ → ℕ) : Prop where
  level : ∀ d, TracePlateau k μ B (P d) (r d)
  below : ∀ d, P d ⊆ C
  mono : Monotone P
  cover : ∀ j ∈ C, ∃ d, j ∈ P d

theorem traceTerrace_of_club
    (hd : δ.IsRegular) (hu : ℵ₀ < δ) (hk : ∀ j, δ < k j)
    (hB : JechSystem (rowArray k) B)
    (hw : ∀ i, pseudopower (omegaStep (k i)) = Order.succ (omegaStep (k i)))
    (hC : IsClub C) (hs : ∀ j ∈ C, (k j).IsSingular)
    (hr : ∀ n : ℕ, ∀ ρ < μ, OnSupport (fun j => finStep (k j) (n+1)) C ρ →
      ρ ∈ range (fun j => finStep (k j) (n+1))) :
    ∃ P r, TraceTerrace k μ B C P r := by
  letI := Cardinal.noMaxOrder hd.aleph0_le
  letI := point_nonempty hd
  have hco : Order.cof (Point δ) = δ := (Ordinal.cof_toType _).trans hd.cof_ord
  have hcf := hco.trans_ne hu.ne'
  have hω : Cardinal.lift.{u,0} (#ℕ) < Cardinal.lift.{0,u} (Order.cof (Point δ)) := by
    simpa only [mk_nat,lift_aleph0,hco] using
      (Cardinal.lift_lt.mpr hu : Cardinal.lift.{0,u} ℵ₀ < Cardinal.lift.{0,u} δ)
  have h0 (j) := (hu.trans (hk j)).le
  have hp (j) := (mk_ord_toType δ).trans_lt (hk j)
  choose m hm using fun j => omegaStep_tail (h0 j) (rowArray_regular h0)
    (rowArray_progressive h0 hp) (hw j)
    (r := fun n => (j,n+1)) (fun _ => rfl) (hB.generates _)
  obtain ⟨b,E,hE,hst,he⟩ := exists_stationary_eqOn_const_of_small_codomain
    hcf hω m (isClub_stationary hcf hC)
  let P (d : ℕ) := {j ∈ C | m j ≤ max b d}
  refine ⟨P,fun d => max b d,?_,fun _ _ hj => hj.1,?_,?_⟩
  · intro d
    refine ⟨?_,fun j hj => hs j hj.1,fun n ρ hρ hon =>
      hr n ρ hρ (hon.mono (fun _ hj => hj.1)),fun j hj n hn => hm j n (hj.2.trans hn)⟩
    exact stationary_mono (fun j hj => ⟨hE hj,(show m j = b from he hj).trans_le
      (le_max_left _ _)⟩) hst
  · exact fun _ _ hn _ hj => ⟨hj.1,hj.2.trans (max_le_max le_rfl hn)⟩
  exact fun j hj => ⟨m j,hj,le_max_right _ _⟩

end InfinitaryCombinatorics.PCF

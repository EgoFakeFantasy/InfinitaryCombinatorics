import InfinitaryCombinatorics.PCF.CutWindow

/-!
# Last graphs above each finite band on the entire cut

A scale on an arbitrary initial trace is not assumed. A single
cut law only supplies a bounded side of a finite band; once the
window is isolated, one last graph works for *all* its extensions.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {I : Type u} {κ ν : Cardinal.{u}} {k : I → Cardinal.{u}}
  {K U : Ideal I} {N m : ℕ} {g : I → ℕ}

structure FiniteWindow (k : I → Cardinal.{u}) (K : Ideal I)
    (κ : Cardinal.{u}) (m : ℕ) : Prop where
  proper : K.IsProper
  base : ∀ j, ℵ₀ ≤ k j
  width : ∀ j, #I < k j
  next : ∀ j, pseudopower (omegaStep (k j)) = Order.succ (omegaStep (k j))
  target : ∀ V : Ideal I, V.IsUltrafilterDual → K.Le V →
    HasTrueCofinality (frame (fun j => Order.succ (omegaStep (k j))) V)
      (length (finStep κ (m+1)))
  lower : ∀ V : Ideal I, V.IsUltrafilterDual → K.Le V → ∀ g ν,
    HasTrueCofinality (frame (pairedRow k g) V) (length ν) → κ < ν
  pure : ∀ V : Ideal I, V.IsUltrafilterDual → K.Le V → ∀ n ν,
    HasTrueCofinality (frame (pairedRow k (fun _ => n)) V) (length ν) →
      finStep κ (n+1) ≤ ν

/-- The endpoint itself reads above the band; every graph
strictly higher modulo a legal law reads inside that band. -/
structure UpperBarrier (k : I → Cardinal.{u}) (K : Ideal I)
    (κ : Cardinal.{u}) (N : ℕ) (g : I → ℕ) : Prop where
  diverges : HeightDiverges K g
  high : ∀ V : Ideal I, V.IsUltrafilterDual → K.Le V → ∀ ν,
    HasTrueCofinality (frame (pairedRow k g) V) (length ν) → finStep κ N < ν
  last : ∀ V : Ideal I, V.IsUltrafilterDual → K.Le V → ∀ f : I → ℕ,
    (V.Eventually fun j => g j < f j) → ∀ ν,
      HasTrueCofinality (frame (pairedRow k f) V) (length ν) → ν ≤ finStep κ N

theorem FiniteWindow.barrier (h : FiniteWindow k K κ m) (hN : m < N) :
    ∃ g, UpperBarrier k K κ N g := by
  classical
  have hr := rowArray_regular h.base
  have hp := rowArray_progressive h.base h.width
  obtain ⟨B,hB⟩ := jech_9_5 hr hp
  let D (j : I) (n : ℕ) := aboveFiniteBand B κ N (j,n+1)
  have hiff (V : Ideal I) (hv : V.IsUltrafilterDual) (hl : K.Le V) (f : I → ℕ)
      (ν) (ht : HasTrueCofinality (frame (pairedRow k f) V) (length ν)) :
      (V.Eventually fun j => D j (f j)) ↔ finStep κ N < ν :=
    aboveFiniteBand.eventually_iff hr hp hB (hv.pushforward _)
      ((raw_height_iff h.base h.width hv _ _).mpr ht) (h.lower V hv hl f ν ht) N
  have ha (n : ℕ) (hn : N ≤ n) : K.Eventually fun j => D j n := by
    apply heightSlab.descend
    intro V hv hl
    obtain ⟨ρ,_,ht⟩ := ultra_tcf_indexed (a := pairedRow k (fun _ => n))
      (fun j => finStep_regular (h.base j) n) hv
    exact (hiff V hv hl _ _ ht).mpr (((finStep_strictMono _) (Nat.lt_succ_of_le hn)).trans_le
      (h.pure _ hv hl n ρ ht))
  have hb : K.Eventually fun j => ∃ n : ℕ, ∀ t ≥ n, ¬ D j t := by
    apply heightSlab.descend
    intro V hv hl
    refine V.eventually_mono
      (raw_height_trap h.base h.width h.next hB hv (h.target V hv hl)).enter ?_
    rintro j ⟨n,hn⟩
    exact ⟨n,fun t ht hD => hD m hN (hn t ht)⟩
  obtain ⟨f,hf,hmax⟩ := last_height_hit (D := D) (f := fun _ => N) hb (ha N le_rfl)
  have hd : HeightDiverges K f := by
    intro n
    exact K.eventually_mono (hmax (fun _ => max N (n+1)) (ha _ (le_max_left _ _)))
      fun _ hi => (le_max_right N (n+1)).trans hi
  obtain ⟨g,hg,hh⟩ := divergent_last_fibre hb hf hd
  refine ⟨g,hg,fun V hv hl ν ht => (hiff _ hv hl _ ν ht).mp
    (hl _ (K.eventually_mono hh fun _ hi => hi.1)),?_⟩
  intro V hv hl f' hgt ν ht
  refine le_of_not_gt fun hlo => hv.1.not_eventually_false ?_
  exact V.eventually_mono
    (V.eventually_and (hl _ hh : V.Eventually fun j => D j (g j) ∧ ∀ l > g j, ¬ D j l)
      (V.eventually_and hgt ((hiff V hv hl f' ν ht).mpr hlo)))
    fun _ hi => hi.1.2 _ hi.2.1 hi.2.2

end InfinitaryCombinatorics.PCF

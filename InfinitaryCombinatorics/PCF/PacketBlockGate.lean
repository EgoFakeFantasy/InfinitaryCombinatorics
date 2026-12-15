import InfinitaryCombinatorics.PCF.PacketReadouts

/-!
# The terminal readout at the replacement site

When a packet and the terminal column of its replacement have
different labels, the discrepancy is witnessed by one generator.
It is bounded in height on each entire ω-block, even if the base
sequence contains many different cardinals in this block.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {I X : Type u} {k : I → Cardinal.{u}} {B : Cardinal.{u} → Set (I × ℕ)}
  {τ ν : Cardinal.{u}} {U : Ideal X}

/-- The comparison is uniform in the base point within an ω-block. -/
theorem JechSystem.block_agreement (hB : JechSystem (rowArray k) B)
    (hk : ∀ i, ℵ₀ ≤ k i) (hp : ∀ i, #I < k i)
    (hw : ∀ i, pseudopower (omegaStep (k i)) = Order.succ (omegaStep (k i)))
    (η : Cardinal.{u}) (x : I) :
    ∃ m : ℕ, ∀ t, omegaStep (k t) = omegaStep (k x) → ∀ n ≥ m,
      ((t,n+1) ∈ B η ↔ (t,0) ∈ B η) := by
  classical
  have hr := rowArray_regular hk
  have hg := rowArray_progressive hk hp
  have hs := omegaStep_singular (hk x)
  let M := omegaStep (k x)
  have hb : ∃ ξ < M, ∀ z, ξ < rowArray k z → rowArray k z < M →
      (z ∈ B η ↔ (x,0) ∈ B η) := by
    by_cases hx : (x,0) ∈ B η
    · obtain ⟨ξ,hξ,h⟩ := (hB.generates (Order.succ M)).tail_of_minimal_pp
        hs hr hg (hw x)
      exact ⟨ξ,hξ,fun z hz hz' =>
        ⟨fun _ => hx,fun _ => hB.transitive _ (x,0) hx (h z hz hz')⟩⟩
    by_contra! hh
    have hco (ξ) (hξ : ξ < M) : ∃ z ∈ B η, ξ < rowArray k z ∧ rowArray k z < M := by
      obtain ⟨z,hz,hz',hne⟩ := hh ξ hξ
      exact ⟨z,by simpa [hx] using hne,hz,hz'⟩
    obtain ⟨ρ,hρ,hρ',ho⟩ := cofinal_support_pp hs hr hco
    have eq : ρ = Order.succ M := le_antisymm (hρ'.trans_eq (hw x)) hρ
    apply hx
    rw [← hB.closed η]
    change OnSupport (rowArray k) (B η) (Order.succ M)
    exact eq ▸ ho
  obtain ⟨ξ,hξ,h⟩ := hb
  let S := {κ | ∃ i, k i = κ ∧ omegaStep κ = M}
  obtain ⟨_,⟨y,rfl,hy⟩,hmin⟩ := wellFounded_lt.has_min S ⟨k x,x,rfl,rfl⟩
  obtain ⟨m,hm⟩ := below_omegaStep (hξ.trans_eq hy.symm)
  refine ⟨m,fun t ht n hn => ?_⟩
  have hle : k y ≤ k t := le_of_not_gt (hmin _ ⟨t,rfl,ht⟩)
  have hlow := (hm.trans_le ((finStep_strictMono _).monotone (Nat.succ_le_succ hn))).trans_le
    ((finStep_strictMono_base _).monotone hle)
  refine (h (t,n+1) hlow ((finStep_lt_omegaStep _ _).trans_eq ht)).trans ?_
  rw [hB.mem_iff hr hg η (x,0),hB.mem_iff hr hg η (t,0)]
  change B (Order.succ M) ⊆ B η ↔ B (Order.succ (omegaStep (k t))) ⊆ B η
  rw [ht]

/-- A mismatch of true cofinalities at one ultrafilter is confined
to the exceptional finite-height part of each block. -/
theorem JechSystem.block_mismatch (hB : JechSystem (rowArray k) B)
    (hk : ∀ i, ℵ₀ ≤ k i) (hp : ∀ i, #I < k i)
    (hw : ∀ i, pseudopower (omegaStep (k i)) = Order.succ (omegaStep (k i)))
    (hu : U.IsUltrafilterDual) (hc : ∀ z, #X < rowArray k z)
    (t : X → I) (n : X → ℕ)
    (ht : HasTrueCofinality (frame (fun x => finStep (k (t x)) (n x + 1)) U) (length τ))
    (hv : HasTrueCofinality (frame (fun x => Order.succ (omegaStep (k (t x)))) U) (length ν))
    (hne : ν ≠ τ) :
    ∃ S : Set X, U.Eventually S ∧
      (∀ x ∈ S, ¬ ((t x,n x + 1) ∈ B (min ν τ) ↔ (t x,0) ∈ B (min ν τ))) ∧
      ∀ i, ∃ m : ℕ, ∀ x ∈ S, omegaStep (k (t x)) = omegaStep (k i) → n x < m := by
  classical
  let r (x : X) := (t x,n x + 1)
  let q (x : X) : I × ℕ := (t x,0)
  have hr := rowArray_regular hk
  have hg := rowArray_progressive hk hp
  have h₁ : HasTrueCofinality (frame (rowArray k ∘ r) U) (length τ) := ht
  have h₂ : HasTrueCofinality (frame (rowArray k ∘ q) U) (length ν) := hv
  have h₃ := (readout_tcf_iff r hr hc hu _).mpr h₁
  have h₄ := (readout_tcf_iff q hr hc hu _).mpr h₂
  let S := {x | ¬ (r x ∈ B (min ν τ) ↔ q x ∈ B (min ν τ))}
  have hS : U.Eventually S := by
    rcases hne.lt_or_gt with hl|hl
    · have he : U.Eventually fun x => q x ∈ B ν :=
        ((hu.pushforward q).small_or_compl_small _).resolve_left
          (ultra_generator hr hg (hB.generates _) (hu.pushforward _) h₄)
      have hs : (U.pushforward r).Small (B ν) :=
        ((hu.pushforward _).small_iff_not_eventually _).mpr fun h =>
          hl.not_ge (hB.tcf_le_of_mem (hu.pushforward _) h₃ h)
      have ho : U.Eventually fun x => r x ∉ B ν :=
        U.subset_small hs (fun _ h => not_not.mp h)
      apply U.eventually_mono (U.eventually_and he ho)
      intro x hx
      simp only [S,min_eq_left hl.le]
      exact fun h => hx.2 (h.mpr hx.1)
    have he : U.Eventually fun x => r x ∈ B τ :=
      ((hu.pushforward r).small_or_compl_small _).resolve_left
        (ultra_generator hr hg (hB.generates _) (hu.pushforward _) h₃)
    have hs : (U.pushforward q).Small (B τ) :=
      ((hu.pushforward _).small_iff_not_eventually _).mpr fun h =>
        hl.not_ge (hB.tcf_le_of_mem (hu.pushforward _) h₄ h)
    have ho : U.Eventually fun x => q x ∉ B τ :=
      U.subset_small hs (fun _ h => not_not.mp h)
    apply U.eventually_mono (U.eventually_and he ho)
    intro x hx
    simp only [S,min_eq_right hl.le]
    exact fun h => hx.2 (h.mp hx.1)
  refine ⟨S,hS,fun _ h => h,fun i => ?_⟩
  obtain ⟨m,hm⟩ := hB.block_agreement hk hp hw (min ν τ) i
  exact ⟨m,fun x hx hix => lt_of_not_ge fun h => hx (hm _ hix _ h)⟩

end InfinitaryCombinatorics.PCF

import InfinitaryCombinatorics.PCF.CoherentJumpClub

/-!
# A single law witnessing a finite prefix of actual row generators

A different choice of the law is allowed at each anchor. At
one anchor the law must serve *all* requested rows.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i j ε : Point δ} {C E T : Set (Point δ)} {U : Ideal (Point δ)}
  {B : Cardinal.{u} → Set (Point δ × ℕ)} {d m n w : ℕ}
  {S : ℕ → Set (Point δ)} {p q : ℕ → ℕ} {A R D X : Set (Point δ)} {γ : Cardinal.{u}}

def TrueRowsAt (k : Point δ → Cardinal.{u})
    (B : Cardinal.{u} → Set (Point δ × ℕ)) (C : Set (Point δ))
    (i j : Point δ) (N : ℕ) : Prop :=
  ∃ U, CutLaw C i U ∧ ∀ n ≤ N, ∃ ν,
    HasTrueCofinality (frame (pairedRow k (fun _ => n)) U) (length ν) ∧
      (j,n+1) ∈ B ν

theorem true_rows_on_tail (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hB : JechSystem (rowArray k) B) (hi : ∃ t, t < i) (N : ℕ) :
    ∃ ε < i, ∀ j ∈ C, ε < j → j < i → TrueRowsAt k B C i j N := by
  let X := {j | j ∈ C ∧ j < i ∧ ¬ TrueRowsAt k B C i j N}
  by_contra h
  have hl : i ∈ StrictLimitPoints X := by
    refine ⟨hi,fun t ht => ?_⟩
    by_contra hn
    apply h
    exact ⟨t,ht,fun j hj htj hji => Classical.byContradiction fun hm =>
      hn ⟨j,⟨hj,hji,hm⟩,htj,hji⟩⟩
  obtain ⟨W,hw,hle⟩ := exists_ultrafilterDual_ideal_extending _ (strict_cut_proper hl)
  obtain ⟨hcut,hX⟩ := cutWindow.law hw hle (C := C) (fun _ hj => ⟨hj.1,hj.2.1⟩)
  choose f _ ht using fun n => ultra_tcf_indexed (a := pairedRow k (fun _ => n))
    (fun j => finStep_regular (hk j) n) hw
  have hall (r : ℕ) : W.Eventually fun j => ∀ n ≤ r, (j,n+1) ∈ B (f n) := by
    induction r with
    | zero =>
      exact W.eventually_mono (pairedRow_generator hk hp hB hw (ht 0))
        (fun _ hj n hn => (Nat.eq_zero_of_le_zero hn).symm ▸ hj)
    | succ r ih =>
      apply W.eventually_mono (W.eventually_and ih (pairedRow_generator hk hp hB hw (ht (r+1))))
      intro j hj n hn
      rcases hn.eq_or_lt with h'|h'
      · exact h'.symm ▸ hj.2
      exact hj.1 n (Nat.le_of_lt_succ h')
  exact hw.1.not_eventually_false
    (W.eventually_mono (W.eventually_and hX (hall N))
      fun _ hj => hj.1.2.2 ⟨W,hcut,fun n hn => ⟨_,ht n,hj.2 n hn⟩⟩)

end InfinitaryCombinatorics.PCF

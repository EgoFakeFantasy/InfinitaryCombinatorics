import InfinitaryCombinatorics.PCF.ObservedColumnSource

/-!
# One threshold for every eligible late finite input
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k b : Point δ → Cardinal.{u}}
  {i j : Point δ} {E Q T S A C D H : Set (Point δ)} {U : Ideal (Point δ)}
  {V : Point δ → Ideal (Point δ)} {G : Cardinal.{u} → Set (Point δ × ℕ)}
  {g : Point δ → Point δ}
  {n m r d : ℕ} {p : ℕ → ℕ} {P : ℕ → Set (Point δ)}
  {x : ℕ → Point δ} {L : Ideal (ULift.{u} ℕ)} {Z : Set ℕ}
  {W : Ideal (Point δ × ℕ)} {y : Point δ × ℕ} {X : Set (Point δ)}
  {z : Point δ → ℕ → Point δ × ℕ}
  {l t : Point δ} {a : ℕ → Point δ} {r' : Point δ × ℕ}
  {I : Type u} {K : Ideal I} {e : I → Point δ} {d' : I → ℕ}
  {R : Set (Point δ × ℕ)}
  {J : Ideal I}
  {Y : Set (Point δ)} {F : Set ℕ} {s : ℕ → ℕ}
/-- A single station threshold works simultaneously at all late
heights, with a choice from the previously fixed finite set.
The threshold may depend on the further club L. -/
theorem simultaneous_observed_capture
    (hd : δ.IsRegular) (hu : ℵ₀ < δ)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hg : StrictMono k) (hc : ContinuousBelow k)
    (ho : SelfRowCap k μ G S d)
    (h : ∀ n > d, ObservedColumn k μ G S (terminalFloor k G E n) d n)
    {L : Set (Point δ)} (hL : IsClub L) :
    ∃ t, ∀ n > d, ∀ j ∈ terminalFloor k G E n, t < j →
      CapturedByPeak k G (S ∩ L) (observedPalette k S (terminalFloor k G E n) n) n j := by
  letI := point_nonempty hd
  have hco : Order.cof (Point δ) = δ := (Ordinal.cof_toType _).trans hd.cof_ord
  have hcf := hco.trans_ne hu.ne'
  have hω : Cardinal.lift.{u,0} (#ℕ) < Cardinal.lift.{0,u} (Order.cof (Point δ)) := by
    simpa only [mk_nat,lift_aleph0,hco] using
      (Cardinal.lift_lt.mpr hu : Cardinal.lift.{0,u} ℵ₀ < Cardinal.lift.{0,u} δ)
  have aux (n : ℕ) : ∃ t, d < n → ∀ j ∈ terminalFloor k G E n, t < j →
      CapturedByPeak k G (S ∩ L) (observedPalette k S (terminalFloor k G E n) n) n j := by
    by_cases hn : d < n
    · obtain ⟨t,ht⟩ := (h n hn).capture hd hu hk hp hg hc hL
      exact ⟨t,fun _ => ht⟩
    exact ⟨Classical.arbitrary _,fun he => (hn he).elim⟩
  choose t ht using aux
  have hi : IsClub (⋂ n, Ici (t n)) := IsClub.iInter hcf hω (fun _ => isClub_Ici _)
  obtain ⟨l,_,hl⟩ := stationary_meets_club ho.plateau.stationary hi
  exact ⟨l,fun n hn j hj hjl => ht n hn j hj
    ((show t n ≤ l from mem_iInter.mp hl n).trans_lt hjl)⟩

end InfinitaryCombinatorics.PCF

import InfinitaryCombinatorics.PCF.RelayAddresses

/-!
# Close the owner set under every chosen height before selecting the source
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {C S E : Set (Point δ)} {J U : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {d : ℕ}
  {V : Point δ → Ideal (Point δ)} {q y : Point δ → Point δ}
  {r : Point δ → ℕ} {i j : Point δ}
  {L : ℕ → Point δ → Cardinal.{u}} {g : ℕ → Point δ → Point δ}
  {T : Set (Point δ)} {e f : ℕ → Point δ}
  {n a R : ℕ} {c b z : ℕ → Cardinal.{u}} {t : Point δ}

/-- One stationary set for every address. The heights are not
chosen after fixing the two consecutive owners. -/
theorem gap_closed_owners (hd : δ.IsRegular) (hu : ℵ₀ < δ)
    (hs : PcfProject.Stationary E) (g : ℕ → Point δ → Point δ) :
    ∃ T ⊆ E, PcfProject.Stationary T ∧ ∀ t ∈ T, ∀ j < t, ∀ n, g n j < t := by
  letI := Cardinal.noMaxOrder hd.aleph0_le
  letI := point_nonempty hd
  have hco : Order.cof (Point δ) = δ := (Ordinal.cof_toType _).trans hd.cof_ord
  have hcf := hco.trans_ne hu.ne'
  have hω : Cardinal.lift.{u,0} (#ℕ) < Cardinal.lift.{0,u} (Order.cof (Point δ)) := by
    simpa only [mk_nat,lift_aleph0,hco] using
      (Cardinal.lift_lt.mpr hu : Cardinal.lift.{0,u} ℵ₀ < Cardinal.lift.{0,u} δ)
  choose A hA hc using fun n => club_closed_below hd hu (g n)
  exact ⟨E ∩ ⋂ n, A n,inter_subset_left,stationary_inter_isClub hcf hs
    (IsClub.iInter hcf hω hA),fun t ht j hj n => hc n t (mem_iInter.mp ht.2 n) j hj⟩

theorem RelayAddresses.interleave (p : RelayAddresses k μ G E y L g)
    (w : OrderedGap k μ G C E d y q V)
    (h : ∀ t ∈ T, ∀ j < t, ∀ n, g n j < t)
    (hf : StrictMono f) (hs : ∀ m, f m ∈ T) (n m : ℕ) :
    f m < y (f m) ∧ y (f m) ≤ g n (f m) ∧ g n (f m) < f (m+1) :=
  ⟨(w.next _).2.1,p.right _ _,h _ (hs _) _ (hf (Nat.lt_succ_self m)) n⟩

end InfinitaryCombinatorics.PCF

import InfinitaryCombinatorics.Principles.StationaryGaps

/-!
# Choosing the points in advance

Given one auxiliary club, take its last point in each half-open gap
whenever possible. If every choice failed, intersect countably many
test clubs and use the open-gap theorem once. At one fixed gap the
selected points would descend strictly. Compare Claim 2.3 in Soukup
and Soukup, *Club guessing for dummies*, arXiv:1003.4670.
-/
namespace InfinitaryCombinatorics
open Set Cardinal PCF Ordinal
universe u
variable {X K : Type u} [LinearOrder X] [WellFoundedLT X]
  [LinearOrder K] [WellFoundedLT K] {κ τ : Cardinal.{u}} {δ : X}

namespace WeakClubGuessing

variable [SuccOrder K]

/-- The right endpoint is allowed so that the maximum exists even
if the auxiliary club accumulates at the endpoint. -/
def Selects (f : K → X) (E : Set X) (p : K → X) : Prop :=
  ∀ i, f i < p i ∧ p i ≤ f (Order.succ i) ∧
    ∀ y ∈ E, f i < y → y ≤ f (Order.succ i) → p i ∈ E ∧ y ≤ p i

omit [WellFoundedLT K] in
theorem select_points [NoMaxOrder K] {f : K → X} (h : StrictMono f)
    {E : Set X} (he : IsClub E) : ∃ p, Selects f E p := by
  have step (i : K) : ∃ z, f i < z ∧ z ≤ f (Order.succ i) ∧
      ∀ y ∈ E, f i < y → y ≤ f (Order.succ i) → z ∈ E ∧ y ≤ z := by
    by_cases hit : ∃ y ∈ E, f i < y ∧ y ≤ f (Order.succ i)
    · obtain ⟨y,hy,l,k⟩ := hit
      obtain ⟨z,hz⟩ := greatest_cut
        (show (E ∩ Iic (f (Order.succ i))).Nonempty from ⟨y,hy,k⟩)
        (fun _ _ hm => PcfProject.strictLimitPoints_subset_of_dirSupClosed he.dirSupClosed hm)
      exact ⟨z,l.trans_le (hz.2 ⟨hy,k⟩),hz.1.2,
        fun _ ha _ hb => ⟨hz.1.1,hz.2 ⟨ha,hb⟩⟩⟩
    exact ⟨_,h (Order.lt_succ i),le_rfl,fun y hy l k => (hit ⟨y,hy,l,k⟩).elim⟩
  choose p hp using step
  exact ⟨p,hp⟩

/-- A single family of selected points meets every club at stationarily
many indices on some row. The test club comes after the selection. -/
theorem stationary_choices [Nonempty X] [NoMaxOrder K] (hk : ℵ₀ < Order.cof K)
    (hx : ℵ₀ < Order.cof X) {S : Set X} {f : X → K → X}
    (hf : ∀ δ ∈ S, ClubEnumeration δ (f δ))
    (hit : ∀ E, IsClub E → ∃ δ ∈ S, Stationary {i | Gap (f δ) E i}) :
    ∃ p : X → K → X,
      (∀ δ ∈ S, ∀ i, f δ i < p δ i ∧ p δ i ≤ f δ (Order.succ i)) ∧
        ∀ E, IsClub E → ∃ δ ∈ S, Stationary {i | p δ i ∈ E} := by
  classical
  let Clubs := {C : Set X // IsClub C}
  choose! pick good using fun (C : Clubs) δ (hδ : δ ∈ S) =>
    select_points (hf δ hδ).strict C.property
  by_contra! bad
  have step (C : Clubs) : ∃ D : Clubs, D.val ⊆ C.val ∧
      ∀ δ ∈ S, ¬ Stationary {i | pick C δ i ∈ D.val} := by
    obtain ⟨E,hE,miss⟩ := bad (pick C)
      (fun δ hδ i => ⟨(good C δ hδ i).1,(good C δ hδ i).2.1⟩)
    exact ⟨⟨E ∩ C.val,hE.inter hx.ne' C.property⟩,inter_subset_right,
      fun δ hδ h => miss δ hδ (h.mono fun _ hi => hi.1)⟩
  obtain ⟨C,hC⟩ := sequence (⟨univ,IsClub.univ⟩ : Clubs) step
  obtain ⟨δ,hδ,stat⟩ := hit _ (omega_inter hx (fun n => (C n).property))
  choose D hd avoid using fun n =>
    (PcfProject.not_stationary_iff_exists_club_avoids _).mp ((hC n).2 δ hδ)
  obtain ⟨i,⟨y,hy,l,k⟩,hi⟩ := stat _ (omega_inter hk hd)
  let u (n) := pick (C n) δ i
  have mem (n) : u n ∈ (C n).val :=
    ((good (C n) δ hδ i).2.2 y (mem_iInter.mp hy n) l k.le).1
  obtain ⟨_,⟨n,rfl⟩,hm⟩ := wellFounded_lt.has_min (range u) (range_nonempty u)
  have both := good (C (n+1)) δ hδ i
  have le : u (n+1) ≤ u n :=
    ((good (C n) δ hδ i).2.2 _ ((hC n).1 (mem (n+1))) both.1 both.2.1).2
  have eq := le_antisymm le (le_of_not_gt (hm _ (mem_range_self (n+1))))
  exact avoid n i (mem_iInter.mp hi n) (show u n ∈ (C (n+1)).val from eq ▸ mem (n+1))

end WeakClubGuessing
end InfinitaryCombinatorics

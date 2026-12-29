import InfinitaryCombinatorics.Principles.ClubCuts
import InfinitaryCombinatorics.Principles.PartitionedClubGuessing

/-!
# The first descent for weak club guessing

Refine each row at indices whose next gap misses a proposed club.
If this could be done forever, every point of the common club above
the countably many first entries would occur in the very first row.
A pressing-down argument makes that tail too long for a bounded part
of the row. Compare Claim 2.2 in D. and L. Soukup, *Club guessing for
dummies*, arXiv:1003.4670.
-/
namespace InfinitaryCombinatorics
open Set Cardinal PCF Ordinal
universe u
variable {X K : Type u} [LinearOrder X] [WellFoundedLT X]
  [LinearOrder K] [WellFoundedLT K] {κ τ : Cardinal.{u}} {δ : X}

namespace WeakClubGuessing

omit [WellFoundedLT X] [WellFoundedLT K] in
theorem bound_entries (hc : ℵ₀ < Order.cof (Iio δ)) (f : ℕ → K → X)
    (hf : ∀ n, ClubEnumeration δ (f n)) (i : K) :
    ∃ a < δ, ∀ n, f n i ≤ a := by
  let v : ℕ → Iio δ := fun n => ⟨f n i,(hf n).below _⟩
  have h : ¬ IsCofinal (range v) := by
    intro h
    exact hc.not_ge ((Order.cof_le h).trans (by simpa using mk_range_le_lift (f := v)))
  by_contra! bad
  apply h
  intro x
  obtain ⟨n,hn⟩ := bad x.val x.property
  exact ⟨v n,mem_range_self _,hn.le⟩

omit [WellFoundedLT K] in
theorem common_cut [SuccOrder K] [NoMaxOrder K] {E : ℕ → Set X} {f : ℕ → K → X}
    (hf : ∀ n, ClubEnumeration δ (f n))
    (avoid : ∀ n, range (f (n+1)) ⊆ f n '' {i | ¬ Gap (f n) (E n) i})
    {y : X} (hy : y ∈ ⋂ n, E n) (low : ∀ n, ∃ i, f n i ≤ y) (high : y < δ) :
    y ∈ range (f 0) := by
  have cuts (n : ℕ) : ∃ z, IsGreatest (range (f n) ∩ Iic y) z := by
    obtain ⟨i,l⟩ := low n
    exact greatest_cut ⟨_,mem_range_self i,l⟩
      (fun x hx => (hf n).club.2.2 x (hx.trans_lt high))
  choose z hz using cuts
  obtain ⟨_,⟨n,rfl⟩,hm⟩ := wellFounded_lt.has_min (range z) (range_nonempty z)
  have least (j) : z n ≤ z j := le_of_not_gt (hm _ (mem_range_self j))
  obtain ⟨i,hi,he⟩ := avoid n (hz (n+1)).1.1
  have back : z (n+1) ≤ z n := (hz n).2 ⟨⟨i,he⟩,(hz (n+1)).1.2⟩
  have eq := he.trans (le_antisymm back (least _))
  by_contra miss
  have l : z 0 < y := lt_of_le_of_ne (hz 0).1.2 (fun e => miss (e ▸ (hz 0).1.1))
  exact hi (gap_of_floor (hf n).strict (mem_iInter.mp hy n) (hz n)
    ((least 0).trans_lt l) eq)

/-- A club cannot be contained, even locally above a regressive bound,
in every row on a stationary set. -/
theorem missed_point (hk : κ.IsRegular) (ht : τ.IsRegular) (lt : κ < τ)
    {S : Set (Point τ)} (hs : Stationary S) {a : Point τ → Point τ}
    (ha : ∀ δ ∈ S, a δ < δ) {f : Point τ → Point κ → Point τ}
    (hf : ∀ δ ∈ S, ClubEnumeration δ (f δ)) {E : Set (Point τ)} (he : IsClub E) :
    ∃ δ ∈ S, ∃ y ∈ E, a δ ≤ y ∧ y < δ ∧ y ∉ range (f δ) := by
  have : NoMaxOrder (Point τ) := Cardinal.noMaxOrder ht.aleph0_le
  have co : Order.cof (Point τ) = τ := (cof_toType _).trans ht.cof_ord
  have hc := ((hk.aleph0_le.trans_lt lt).trans_eq co.symm).ne'
  have sm (x : Point τ) : #(Iic x) < Order.cof (Point τ) :=
    Cardinal.lift_lt.mp (PcfProject.smallInitialSegments_ord_toType_of_isRegular ht x)
  obtain ⟨m,hm⟩ := Stationary.press_down hc sm hs ha
  have hE := he.inter hc (PcfProject.isClub_Ici m)
  obtain ⟨b,cb,lim⟩ := club_cof_point hk ht lt hE
  have hb : b ∈ PcfProject.StrictLimitPoints ((E ∩ Ici m) ∩ Iio b) := by
    refine ⟨lim.1,fun x hx => ?_⟩
    obtain ⟨y,hy,l,k⟩ := lim.2 x hx
    exact ⟨y,⟨hy,k⟩,l,k⟩
  obtain ⟨B,hB,ord,sub⟩ := thin_club_guess hk.aleph0_le cb inter_subset_right hb
  obtain ⟨c,l⟩ := exists_gt b
  obtain ⟨δ,⟨hδ,haδ⟩,k⟩ := hm _ (PcfProject.isClub_Ici c)
  have bd := l.trans_le (show c ≤ δ from k)
  have small := hB.inter_small (hf δ hδ).club (hf δ hδ).order_type bd
  by_contra miss
  have incl : B ⊆ range (f δ) := by
    intro y hy
    obtain ⟨hye,hym⟩ := sub _ hE inter_subset_left hy
    by_contra hy'
    exact miss ⟨δ,hδ,y,hye,haδ.trans_le hym,(hB.1 hy : y < b).trans bd,hy'⟩
  rw [inter_eq_self_of_subset_left incl] at small
  exact small.ne ((congrArg Ordinal.card ord).trans (card_ord _))

end WeakClubGuessing
end InfinitaryCombinatorics

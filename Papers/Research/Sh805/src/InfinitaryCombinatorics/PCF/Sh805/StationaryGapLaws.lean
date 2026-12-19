import InfinitaryCombinatorics.PCF.Sh805.TerminalLawSplit
import InfinitaryCombinatorics.PCF.Sh805.TowerNonreflection

/-!
# Collecting high countable sites on a single ambient club
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν κ : Cardinal.{u}} {k b : Point δ → Cardinal.{u}}
  {i j : Point δ} {E Q T S C : Set (Point δ)} {U : Ideal (Point δ)}
  {V : Point δ → Ideal (Point δ)} {G : Cardinal.{u} → Set (Point δ × ℕ)}
  {n m : ℕ} {D : Set (Iio i)} {I : Type u} {K : Ideal I} {e : I → Point δ} {v : I → ℕ}
  {F : Cardinal.{u} → Cardinal.{u}}
  {A H : Set (Point δ)} {g : Point δ → Point δ} {w : Point κ → Point δ}
def highCountableSites (k b : Point δ → Cardinal.{u}) (A : Set (Point δ)) : Set (Point δ) :=
  {j ∈ A | Order.cof (Iio j) = ℵ₀ ∧ omegaSquareStep (k j) < b j}

theorem highCountableSites.above (hj : j ∈ highCountableSites k b A) :
    horizontalRow k 0 j < b j := by
  have hle : omegaStep (omegaStep (k j)) ≤ omegaSquareStep (k j) :=
    le_ciSup (f := fun n : ℕ => omegaStep^[n] (k j)) Cardinal.bddAbove_of_small 2
  exact ((Order.succ_le_of_lt (lt_omegaStep _)).trans hle).trans_lt hj.2.2

/-- Only in the complementary branch do we remove a nonstationary set.
The witness A is global, not chosen separately for each later cut. -/
theorem RecurrentPrefixTower.countable_alternative (q : RecurrentPrefixTower k μ G E Q T V b)
    (hd : δ.IsRegular) (hu : ℵ₀ < δ) :
    PcfProject.Stationary {i ∈ T | Order.cof (Iio i) = ℵ₀ ∧ b i ∉ range (horizontalRow k 0)} ∨
    ∃ A ⊆ StrictLimitPoints T, IsClub A ∧
      ∀ i ∈ A, Order.cof (Iio i) = ℵ₀ → b i ∈ range (horizontalRow k 0) := by
  letI := Cardinal.noMaxOrder hd.aleph0_le
  letI := point_nonempty hd
  have hcf := cof_ord_toType_ne_aleph0_of_isRegular_of_aleph0_lt hd hu
  apply or_iff_not_imp_left.mpr
  intro hn
  obtain ⟨L,hL,hl⟩ := (not_stationary_iff_exists_club_avoids _).mp hn
  refine ⟨StrictLimitPoints T ∩ L,inter_subset_left,
    (strictLimitPoints_isClub hcf q.club.isCofinal).inter hcf hL,?_⟩
  intro i hi hs
  by_contra h
  exact hl i hi.2 ⟨strictLimitPoints_subset_of_dirSupClosed q.club.dirSupClosed hi.1,hs,h⟩

end InfinitaryCombinatorics.PCF

/-!
# Shifted addresses for the whole countable high set
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν κ : Cardinal.{u}} {k b : Point δ → Cardinal.{u}}
  {i j : Point δ} {E Q T S C : Set (Point δ)} {U : Ideal (Point δ)}
  {V : Point δ → Ideal (Point δ)} {G : Cardinal.{u} → Set (Point δ × ℕ)}
  {n m : ℕ} {D : Set (Iio i)} {I : Type u} {K : Ideal I} {e : I → Point δ} {v : I → ℕ}
  {F : Cardinal.{u} → Cardinal.{u}}
  {A H : Set (Point δ)} {g : Point δ → Point δ} {w : Point κ → Point δ}
structure GapAddresses (k b : Point δ → Cardinal.{u}) (T S : Set (Point δ))
    (g : Point δ → Point δ) : Prop extends TowerAddresses k b T S g where
  moved : ∀ j ∈ S, j < g j
  high : ∀ j ∈ S, Order.cof (Iio j) = ℵ₀ ∧ omegaSquareStep (k j) < b j

theorem GapAddresses.off (p : GapAddresses k b T S g) : Disjoint (g '' S) T :=
  p.toTowerAddresses.off_club p.moved

theorem RecurrentPrefixTower.gap_addresses (q : RecurrentPrefixTower k μ G E Q T V b)
    (h : CutRowData k μ G C) (hs : A ⊆ StrictLimitPoints T)
    (he : ∀ j ∈ A, Order.cof (Iio j) = ℵ₀ → b j ∈ range (horizontalRow k 0)) :
    ∃ g, GapAddresses k b T (highCountableSites k b A) g := by
  obtain ⟨g,p⟩ := q.addresses h.uncountable h.large h.strict h.continuous
    (S := highCountableSites k b A) (fun _ hj => hs hj.1) (fun _ hj => he _ hj.1 hj.2.1)
  refine ⟨g,p,fun j hj => (p.lower j hj).lt_of_ne ?_,fun _ hj => hj.2⟩
  intro hfix
  exact (highCountableSites.above hj).ne ((congrArg (horizontalRow k 0) hfix).trans (p.value j hj))

/-- All laws use the full original index type and the very same g. -/
theorem GapAddresses.push (p : GapAddresses k b T S g)
    (hi : i ∈ T) (hU : CutLaw S i U) : CutLaw (g '' S) i (U.pushforward g) := by
  refine ⟨hU.ultra.pushforward g,?_,?_⟩
  · exact U.eventually_mono hU.sites fun j hj =>
      ⟨mem_image_of_mem _ hj.1,p.upper _ hj.1 _ hi hj.2⟩
  intro t ht
  exact U.eventually_mono (U.eventually_and hU.sites (hU.finalSeg t ht))
    fun _ hj => hj.2.trans_le (p.lower _ hj.1.1)

end InfinitaryCombinatorics.PCF

/-!
# One outer law, the prescribed shift and the prescribed Fubini join
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν κ : Cardinal.{u}} {k b : Point δ → Cardinal.{u}}
  {i j : Point δ} {E Q T S C : Set (Point δ)} {U : Ideal (Point δ)}
  {V : Point δ → Ideal (Point δ)} {G : Cardinal.{u} → Set (Point δ × ℕ)}
  {n m : ℕ} {D : Set (Iio i)} {I : Type u} {K : Ideal I} {e : I → Point δ} {v : I → ℕ}
  {F : Cardinal.{u} → Cardinal.{u}}
  {A H : Set (Point δ)} {g : Point δ → Point δ} {w : Point κ → Point δ}
structure GapTerminalReadings (k b : Point δ → Cardinal.{u})
    (G : Cardinal.{u} → Set (Point δ × ℕ)) (Q S : Set (Point δ))
    (g : Point δ → Point δ) (i : Point δ) (V : Point δ → Ideal (Point δ))
    (U : Ideal (Point δ)) : Prop extends TerminalLawPair k b G Q i V U where
  pushed : CutLaw (g '' S) i (U.pushforward g)
  same : HasTrueCofinality (frame (horizontalRow k 0) (U.pushforward g)) (length (b i))
  outside : (U.pushforward g).Eventually fun j => (j,0) ∉ G (horizontalRow k 0 i)

theorem GapAddresses.readings (p : GapAddresses k b T S g)
    (q : RecurrentPrefixTower k μ G E Q T V b) (h : CutRowData k μ G C)
    (hq : Q ⊆ E) (hi : i ∈ T) (hm : b i ∉ range (horizontalRow k 0))
    (f : FrozenTrace k G C i D) (hU : CutLaw (S ∩ cutSlice C i D) i U) :
    GapTerminalReadings k b G Q S g i V U := by
  have hp := p.push hi (hU.enlarge inter_subset_left)
  have ht := p.toTowerAddresses.terminal q h.aleph h.size h.system hq hp
  have hle : omegaStep (omegaStep (k i)) ≤ omegaSquareStep (k i) :=
    le_ciSup (f := fun n : ℕ => omegaStep^[n] (k i)) Cardinal.bddAbove_of_small 2
  have hh : horizontalRow k 0 i < b i :=
    ((Order.succ_le_of_lt (lt_omegaStep _)).trans hle).trans_lt (q.sharp i hi hm)
  refine ⟨f.pair h q hq hh (inter_subset_left.trans p.sub) inter_subset_right hU,hp,ht,?_⟩
  exact (hp.ultra.eventually_or_eventually_not _).resolve_left fun he =>
    hh.not_ge (terminal_le_of_mem h.aleph h.size h.system hp.ultra ht he)

end InfinitaryCombinatorics.PCF

/-!
# Saturating the frozen club by the same global set of sites
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν κ : Cardinal.{u}} {k b : Point δ → Cardinal.{u}}
  {i j : Point δ} {E Q T S C : Set (Point δ)} {U : Ideal (Point δ)}
  {V : Point δ → Ideal (Point δ)} {G : Cardinal.{u} → Set (Point δ × ℕ)}
  {n m : ℕ} {D : Set (Iio i)} {I : Type u} {K : Ideal I} {e : I → Point δ} {v : I → ℕ}
  {F : Cardinal.{u} → Cardinal.{u}}
  {A H : Set (Point δ)} {g : Point δ → Point δ} {w : Point κ → Point δ}
structure GapTrace (k : Point δ → Cardinal.{u}) (G : Cardinal.{u} → Set (Point δ × ℕ))
    (C S : Set (Point δ)) (i : Point δ) (D : Set (Iio i)) : Prop extends FrozenTrace k G C i D where
  saturated : ∀ j ∈ D, Order.cof (Iio j.val) = ℵ₀ → j.val ∈ S

theorem GapTrace.reflects (p : GapTrace k G C S i D) (hs : S ⊆ C) :
    ReflectsAt (S ∩ cutSlice C i D) i := by
  apply stationary_mono _
    (stationary_inter_isClub p.uncountable.ne' (countable_stations_reflect p.uncountable) p.club)
  intro j hj
  have h := p.saturated j hj.2 hj.1
  exact ⟨h,hs h,j.property,hj.2⟩

theorem RecurrentPrefixTower.gap_trace (q : RecurrentPrefixTower k μ G E Q T V b)
    (h : CutRowData k μ G C) (hA : IsClub A) (hs : A ⊆ StrictLimitPoints T)
    (hi : ℵ₀ < Order.cof (Iio i)) (ht : i ∈ T)
    (ha : i ∈ StrictLimitPoints A) (hm : b i ∉ range (horizontalRow k 0)) :
    ∃ D : Set (Iio i), GapTrace k G C (highCountableSites k b A) i D := by
  obtain ⟨L,f⟩ := h.local_club hi
  obtain ⟨P,hP,hp⟩ := q.missed_reflection h.uncountable h.size h.strict h.continuous hi ht hm
  have hD := f.club.inter hi.ne' (hP.inter hi.ne' (initial_club_at_accumulation hA ha))
  refine ⟨_,⟨hi,hD,?_⟩,?_⟩
  · rintro j ⟨hc,hj,hjl,_,_⟩ n
    exact f.read j ⟨hc,hj,hjl⟩ n
  intro j hj hco
  have hb := strictLimitPoints_subset_of_dirSupClosed q.club.dirSupClosed (hs hj.2.2)
  exact ⟨hj.2.2,hco,(hp j hj.2.1 hb).1⟩

end InfinitaryCombinatorics.PCF

/-!
# Stationary omitted cuts see the unshifted low law and both high laws
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν κ : Cardinal.{u}} {k b : Point δ → Cardinal.{u}}
  {i j : Point δ} {E Q T S C : Set (Point δ)} {U : Ideal (Point δ)}
  {V : Point δ → Ideal (Point δ)} {G : Cardinal.{u} → Set (Point δ × ℕ)}
  {n m : ℕ} {D : Set (Iio i)} {I : Type u} {K : Ideal I} {e : I → Point δ} {v : I → ℕ}
  {F : Cardinal.{u} → Cardinal.{u}}
  {A H : Set (Point δ)} {g : Point δ → Point δ} {w : Point κ → Point δ}
/-- A cut in the second branch is an actual omission, not just a
large value or a reflection point of a threshold test. -/
def SplitAtGap (k b : Point δ → Cardinal.{u}) (G : Cardinal.{u} → Set (Point δ × ℕ))
    (C Q T S : Set (Point δ)) (g : Point δ → Point δ)
    (V : Point δ → Ideal (Point δ)) (i : Point δ) : Prop :=
  i ∈ T ∧ b i ∉ range (horizontalRow k 0) ∧ ℵ₀ < Order.cof (Iio i) ∧
    ∃ D : Set (Iio i), GapTrace k G C S i D ∧ ReflectsAt (S ∩ cutSlice C i D) i ∧
      ∀ U, CutLaw (S ∩ cutSlice C i D) i U → GapTerminalReadings k b G Q S g i V U

theorem GapAddresses.split_stationary
    (p : GapAddresses k b T (highCountableSites k b A) g)
    (q : RecurrentPrefixTower k μ G E Q T V b) (h : CutRowData k μ G C)
    (hd : δ.IsRegular) (hq : Q ⊆ E) (ht : T ⊆ C) (hA : IsClub A)
    (hs : A ⊆ StrictLimitPoints T)
    (he : ∀ j ∈ A, Order.cof (Iio j) = ℵ₀ → b j ∈ range (horizontalRow k 0)) :
    PcfProject.Stationary {i | SplitAtGap k b G C Q T (highCountableSites k b A) g V i} := by
  letI := Cardinal.noMaxOrder hd.aleph0_le
  letI := point_nonempty hd
  have hcf := cof_ord_toType_ne_aleph0_of_isRegular_of_aleph0_lt hd h.uncountable
  apply stationary_mono _ (stationary_inter_isClub hcf q.missed
    (strictLimitPoints_isClub hcf hA.isCofinal))
  rintro i ⟨⟨hi,hm⟩,ha⟩
  have hco := (aleph0_le_cof_initial ha).lt_of_ne' fun hc => hm
    (he i (strictLimitPoints_subset_of_dirSupClosed hA.dirSupClosed ha) hc)
  obtain ⟨D,f⟩ := q.gap_trace h hA hs hco hi ha hm
  exact ⟨hi,hm,hco,D,f,f.reflects (p.sub.trans ht),
    fun _ hU => p.readings q h hq hi hm f.toFrozenTrace hU⟩

end InfinitaryCombinatorics.PCF

/-!
# The countable omission or a global simultaneous gap pattern
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν κ : Cardinal.{u}} {k b : Point δ → Cardinal.{u}}
  {i j : Point δ} {E Q T S C : Set (Point δ)} {U : Ideal (Point δ)}
  {V : Point δ → Ideal (Point δ)} {G : Cardinal.{u} → Set (Point δ × ℕ)}
  {n m : ℕ} {D : Set (Iio i)} {I : Type u} {K : Ideal I} {e : I → Point δ} {v : I → ℕ}
  {F : Cardinal.{u} → Cardinal.{u}}
  {A H : Set (Point δ)} {g : Point δ → Point δ} {w : Point κ → Point δ}
theorem SplitAtGap.stationary_sites (hd : δ.IsRegular) (hu : ℵ₀ < δ)
    (hh : PcfProject.Stationary {i | SplitAtGap k b G C Q T S g V i}) :
    PcfProject.Stationary S := by
  letI := Cardinal.noMaxOrder hd.aleph0_le
  letI := point_nonempty hd
  have hcf := cof_ord_toType_ne_aleph0_of_isRegular_of_aleph0_lt hd hu
  intro A hA
  obtain ⟨i,⟨_,_,_,D,_,href,_⟩,ha⟩ := hh _ (strictLimitPoints_isClub hcf hA.isCofinal)
  obtain ⟨j,hj,hja⟩ := href _ (initial_club_at_accumulation hA ha)
  exact ⟨j.val,hj.1,hja⟩

/-- Either actual omissions already occur stationarily often at
countable cofinality, or a *single* shifted set works simultaneously
below stationary many genuinely omitted cuts. It is the domain S
which is stationary, not its image in the gaps. -/
theorem RecurrentPrefixTower.stationary_gap_laws (q : RecurrentPrefixTower k μ G E Q T V b)
    (h : CutRowData k μ G C) (hd : δ.IsRegular) (hq : Q ⊆ E) (ht : T ⊆ C) :
    PcfProject.Stationary {i ∈ T | Order.cof (Iio i) = ℵ₀ ∧ b i ∉ range (horizontalRow k 0)} ∨
    ∃ S g, PcfProject.Stationary S ∧ GapAddresses k b T S g ∧ Disjoint (g '' S) T ∧
      PcfProject.Stationary {i | SplitAtGap k b G C Q T S g V i} := by
  rcases q.countable_alternative hd h.uncountable with hbad | ⟨A,hs,hA,he⟩
  · exact Or.inl hbad
  obtain ⟨g,p⟩ := q.gap_addresses h hs he
  have hh := p.split_stationary q h hd hq ht hA hs he
  exact Or.inr ⟨_,g,SplitAtGap.stationary_sites hd h.uncountable hh,p,p.off,hh⟩

end InfinitaryCombinatorics.PCF

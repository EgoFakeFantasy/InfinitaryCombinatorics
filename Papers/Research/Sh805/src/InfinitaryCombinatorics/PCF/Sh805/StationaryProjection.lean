import InfinitaryCombinatorics.PCF.Sh805.SplitLaws

/-!
# Stationary projections of a fixed scale modulo bounded stations

One cutoff works on every subset of the remaining stations, even on the
whole tail. The club is on the ordinal indexing the scale. No change of
the given sequence, local product, or comparison ideal is made.

These are projection and covering criteria, not the existence of a low
reading in Sh:805, Theorem 2.7.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {I : Type u} {δ τ ν : Cardinal.{u}} {a : I → Cardinal.{u}}
  {s : I → Point δ} {F : Point τ → Section a} {e : Point δ}
  {X : Set I} {D : Set (Point τ)}

/-- The ideal of subsets with bounded station numbers. Distinct coordinates
may share their station; station numbers need not be the factor labels. -/
def stationBounded (s : I → Point δ) [Nonempty (Point δ)] : Ideal I where
  Small Q := ∃ b, ∀ i, Q i → s i ≤ b
  empty_small := ⟨Classical.arbitrary _,fun _ h => h.elim⟩
  subset_small := by
    rintro _ _ ⟨b,hb⟩ h
    exact ⟨b,fun i hi => hb i (h i hi)⟩
  union_small := by
    rintro _ _ ⟨b,hb⟩ ⟨c,hc⟩
    exact ⟨max b c,fun i hi => hi.elim
      (fun h => (hb i h).trans (le_max_left _ _))
      (fun h => (hc i h).trans (le_max_right _ _))⟩

theorem stationBounded.eventually_iff [Nonempty (Point δ)] {Q : I → Prop} :
    (stationBounded s).Eventually Q ↔ ∃ b, ∀ i, b < s i → Q i := by
  constructor
  · rintro ⟨b,hb⟩
    exact ⟨b,fun i hi => not_not.mp fun h => hi.not_ge (hb i h)⟩
  rintro ⟨b,hb⟩
  exact ⟨b,fun i hi => le_of_not_gt fun h => hi (hb i h)⟩

theorem stationBounded.proper [Nonempty (Point δ)] [NoMaxOrder (Point δ)]
    (hs : IsCofinal (range s)) : (stationBounded s).IsProper := by
  rintro ⟨b,hb⟩
  obtain ⟨c,hc⟩ := exists_gt b
  obtain ⟨_,⟨i,rfl⟩,hi⟩ := hs c
  exact (hc.trans_le hi).not_ge (hb i trivial)

/-- On every part of one fixed tail, every local section is beaten
pointwise at stationarily many indices of the original sequence. -/
def StationaryProjection (s : I → Point δ) (F : Point τ → Section a) (e : Point δ) : Prop :=
  ∀ X : Set I, X ⊆ {i | e < s i} →
    ∀ g : Section (fun i : X => a i.val),
      PcfProject.Stationary {α | ∀ i : X, g i < F α i.val}

/-- Extend partial rows and take the coordinatewise strict bound in the
original factors. Domains may overlap or be empty. -/
private theorem bound_partial_rows {Y : Type u} (hr : ∀ i, (a i).IsRegular)
    (ha : ∀ i, #Y < a i) (X : Y → Set I)
    (g : ∀ y, Section (fun i : X y => a i.val)) :
    ∃ v : Section a, ∀ y, ∀ i : X y, g y i < v i.val := by
  classical
  let f (y : Y) (i : I) : Point (a i) :=
    if hi : i ∈ X y then g y ⟨i,hi⟩ else Ordinal.ToType.mk ⟨0,(hr i).ord_pos⟩
  obtain ⟨v,hv⟩ := section_bound hr ha f
  exact ⟨v,fun y i => by simpa only [f,dite_eq_left i.property] using hv y i.val⟩

/-- It suffices that every club restriction be cofinal modulo bounded
stations. Even weak cofinality suffices: bound the counterexamples strictly
before applying cofinality. No bound on the number of coordinates is needed. -/
theorem stationary_projection_on_of_club {P : Set (Point τ)}
    (hd : ℵ₀ ≤ δ) (ht : τ.IsRegular) (hl : δ < τ)
    (hr : ∀ i, (a i).IsRegular) (ha : ∀ i, δ < a i)
    (hc : ∀ D : Set (Point τ), IsClub D → ∀ g : Section a,
      ∃ α ∈ P ∩ D, ∃ b, ∀ i, b < s i → g i ≤ F α i) :
    ∃ e, ∀ X : Set I, X ⊆ {i | e < s i} →
      ∀ g : Section (fun i : X => a i.val),
        PcfProject.Stationary {α | α ∈ P ∧ ∀ i : X, g i < F α i.val} := by
  classical
  by_contra hn
  push Not at hn
  choose X hX g hg using hn
  choose D hD avoid using fun b => (not_stationary_iff_exists_club_avoids _).mp (hg b)
  obtain ⟨v,hv⟩ := bound_partial_rows hr (fun i => (mk_ord_toType _).trans_lt (ha i)) X g
  have hco : Order.cof (Point τ) = τ := (Ordinal.cof_toType _).trans ht.cof_ord
  have hs : lift.{u} #(Point δ) < lift.{u} (Order.cof (Point τ)) :=
    lift_lt.mpr ((mk_ord_toType _).trans_lt (hl.trans_eq hco.symm))
  have hclub := IsClub.iInter (hco.trans_ne (hd.trans_lt hl).ne') hs hD
  obtain ⟨α,⟨hP,hα⟩,b,hb⟩ := hc _ hclub v
  refine avoid b α (mem_iInter.mp hα b) ⟨hP,?_⟩
  intro i
  exact (hv b i).trans_le (hb _ (hX b i.property))

/-- Projection without a prescribed stationary subset. -/
theorem stationary_projection_of_club (hd : ℵ₀ ≤ δ) (ht : τ.IsRegular) (hl : δ < τ)
    (hr : ∀ i, (a i).IsRegular) (ha : ∀ i, δ < a i)
    (hc : ∀ D : Set (Point τ), IsClub D → ∀ g : Section a,
      ∃ α ∈ D, ∃ b, ∀ i, b < s i → g i ≤ F α i) :
    ∃ e, StationaryProjection s F e := by
  obtain ⟨c,hc'⟩ := stationary_projection_on_of_club (P := univ) (s := s) (F := F)
    hd ht hl hr ha (fun D hD g => by simpa only [univ_inter] using hc D hD g)
  refine ⟨c,fun X hx g => ?_⟩
  refine PcfProject.stationary_mono ?_ (hc' X hx g)
  exact fun _ h => h.2

/-- The original index can also be required to be in a given stationary
set. The cutoff may depend on P, not on the subsequently tested club. -/
theorem RowScale.stationary_projection_on [Nonempty (Point δ)]
    (p : RowScale (stationBounded s) F)
    (hd : ℵ₀ ≤ δ) (ht : τ.IsRegular) (hl : δ < τ)
    (hr : ∀ i, (a i).IsRegular) (ha : ∀ i, δ < a i)
    {P : Set (Point τ)} (hP : PcfProject.Stationary P) :
    ∃ e, ∀ X : Set I, X ⊆ {i | e < s i} →
      ∀ g : Section (fun i : X => a i.val),
        PcfProject.Stationary {α | α ∈ P ∧ ∀ i : X, g i < F α i.val} := by
  apply stationary_projection_on_of_club hd ht hl hr ha
  intro D hD g
  let _ := Cardinal.noMaxOrder ht.aleph0_le
  have hcf := cof_ord_toType_ne_aleph0_of_isRegular_of_aleph0_lt ht (hd.trans_lt hl)
  obtain ⟨x,hx⟩ := p.cofinal g
  obtain ⟨y,hy⟩ := exists_gt x
  obtain ⟨z,hz,hyz⟩ := stationary_isCofinal (stationary_inter_isClub hcf hP hD) y
  refine ⟨z,hz,stationBounded.eventually_iff.mp ?_⟩
  exact (stationBounded s).eventually_mono
    ((stationBounded s).eventually_and hx (p.inc (hy.trans_le hyz)))
    fun _ h => (h.1.trans h.2).le

/-- Use the supplied row scale as is. The global ideal here is exactly
boundedness of station numbers, not nonstationarity. -/
theorem RowScale.stationary_projection [Nonempty (Point δ)]
    (p : RowScale (stationBounded s) F)
    (hd : ℵ₀ ≤ δ) (ht : τ.IsRegular) (hl : δ < τ)
    (hr : ∀ i, (a i).IsRegular) (ha : ∀ i, δ < a i) :
    ∃ e, StationaryProjection s F e := by
  have hu : PcfProject.Stationary (univ : Set (Point τ)) := by
    intro D hD
    obtain ⟨x,hx,_⟩ := hD.isCofinal (point_nonempty ht).some
    exact ⟨x,trivial,hx⟩
  obtain ⟨c,hc⟩ := p.stationary_projection_on hd ht hl hr ha hu
  refine ⟨c,fun X hx g => ?_⟩
  refine PcfProject.stationary_mono ?_ (hc X hx g)
  exact fun _ h => h.2

/-- Restriction to the indicated coordinates preserves the two scale
properties. For an unbounded projection the new ideal is proper. -/
theorem RowScale.restrict_stations [Nonempty (Point δ)]
    (p : RowScale (stationBounded s) F) (hr : ∀ i, (a i).IsRegular) (X : Set I) :
    RowScale (A := fun i : X => a i.val) (stationBounded fun i : X => s i.val)
      (fun α i => F α i.val) := by
  classical
  constructor
  · intro x y hxy
    obtain ⟨b,hb⟩ := stationBounded.eventually_iff.mp (p.inc hxy)
    exact stationBounded.eventually_iff.mpr ⟨b,fun j h => hb j.val h⟩
  intro g
  let v (i : I) : Point (a i) :=
    if hi : i ∈ X then g ⟨i,hi⟩ else Ordinal.ToType.mk ⟨0,(hr i).ord_pos⟩
  obtain ⟨α,hα⟩ := p.cofinal v
  obtain ⟨b,hb⟩ := stationBounded.eventually_iff.mp hα
  refine ⟨α,stationBounded.eventually_iff.mpr ⟨b,fun j h => ?_⟩⟩
  simpa only [v,dite_eq_left j.property] using hb j.val h

/-- On any unbounded set of stations the history map is already injective
by strict increase. No cutoff or calibration is involved. -/
theorem RowScale.history_eq [Nonempty (Point δ)]
    (p : RowScale (stationBounded s) F) (ht : τ.IsRegular)
    (hx : ∀ b, ∃ i ∈ X, b < s i) (hd : IsCofinal D) :
    #((fun α => (fun i : X => F α i.val)) '' D) = τ := by
  have hne (x y) (hxy : x < y) : (fun i : X => F x i.val) ≠ fun i : X => F y i.val := by
    obtain ⟨b,hb⟩ := stationBounded.eventually_iff.mp (p.inc hxy)
    obtain ⟨i,hi,hl⟩ := hx b
    exact fun h => (hb i hl).ne (congrFun h ⟨i,hi⟩)
  have hinj : Function.Injective (fun α => (fun i : X => F α i.val)) := by
    intro x y h
    exact le_antisymm (le_of_not_gt fun hy => hne _ _ hy h.symm)
      (le_of_not_gt fun hx => hne _ _ hx h)
  rw [mk_image_eq hinj]
  have hco : Order.cof (Point τ) = τ := (Ordinal.cof_toType _).trans ht.cof_ord
  exact le_antisymm ((mk_set_le D).trans_eq (mk_ord_toType _))
    (hco.symm.trans_le (Order.cof_le hd))

/-- One index meets all local demands at once. The supports need not be
bounded and their union may be the entire tail. -/
theorem StationaryProjection.simultaneous (p : StationaryProjection s F e)
    (hr : ∀ i, (a i).IsRegular) (ha : ∀ i, δ < a i)
    {Y : Type u} (hy : #Y ≤ δ) (X : Y → Set I) (hx : ∀ y, X y ⊆ {i | e < s i})
    (g : ∀ y, Section (fun i : X y => a i.val)) :
    PcfProject.Stationary {α | ∀ y, ∀ i : X y, g y i < F α i.val} := by
  obtain ⟨v,hv⟩ := bound_partial_rows hr (fun i => hy.trans_lt (ha i)) X g
  refine PcfProject.stationary_mono ?_ (p _ Subset.rfl (fun i => v i.val))
  intro α hα y i
  exact (hv y i).trans (hα ⟨i.val,hx y i.property⟩)

/-- The same starting station can be used for fewer than δ many scales.
Their lengths and coordinate domains can all be different. -/
theorem common_projection_tail {Y : Type u} {J : Y → Type u}
    {b : ∀ y, J y → Cardinal.{u}} {σ : Y → Cardinal.{u}}
    {t : ∀ y, J y → Point δ} {G : ∀ y, Point (σ y) → Section (b y)}
    (hd : δ.IsRegular) (hy : #Y < δ)
    (hp : ∀ y, ∃ c, StationaryProjection (t y) (G y) c) :
    ∃ c, ∀ y, StationaryProjection (t y) (G y) c := by
  choose d hd' using hp
  obtain ⟨c,hc⟩ := strict_bound hd hy d
  exact ⟨c,fun y X hx => hd' y X (fun _ hi => (hc y).trans (hx hi))⟩

section Local

variable {U : Ideal X} {H : Set (Section (fun i : X => a i.val))}

/-- Membership in the covering family may depend on the scale index, but
all comparisons must use this same ideal on the same original coordinates. -/
def ProjectionCaps (F : Point τ → Section a) (X : Set I) (U : Ideal X)
    (D : Set (Point τ)) (H : Set (Section (fun i : X => a i.val))) : Prop :=
  ∀ α ∈ D, ∃ g ∈ H, U.Eventually fun i => F α i.val ≤ g i

/-- On each prescribed club, covering the projections is equivalent to
cofinality in the whole local reduced product, with the very same caps. -/
theorem StationaryProjection.caps_iff (p : StationaryProjection s F e)
    (hx : X ⊆ {i | e < s i}) (hd : IsClub D) :
    ProjectionCaps F X U D H ↔
      (frame (fun i : X => a i.val) U).IsCofinalFamily (fun g : H => g.val) := by
  constructor
  · intro hc v
    obtain ⟨α,hα,hD⟩ := p X hx v D hd
    obtain ⟨g,hg,h⟩ := hc α hD
    exact ⟨⟨g,hg⟩,U.eventually_mono h fun i hi => (hα i).le.trans hi⟩
  intro hc α _
  obtain ⟨g,hg⟩ := hc (fun i => F α i.val)
  exact ⟨g.val,g.property,hg⟩

theorem StationaryProjection.caps_lower (p : StationaryProjection s F e)
    (hx : X ⊆ {i | e < s i}) (hd : IsClub D)
    (ht : HasTrueCofinality (frame (fun i : X => a i.val) U) (length ν))
    (hc : ProjectionCaps F X U D H) : ν ≤ #H :=
  (mk_length_level ν).symm.trans_le (ht.cardinal_le_of_cofinalFamily
    (fun g : H => g.val) ((p.caps_iff hx hd).mp hc))

/-- The exact minimum for a preassigned club. Both inequalities use the
local true cofinality, not the length of the original scale. -/
theorem StationaryProjection.caps_cost (p : StationaryProjection s F e)
    (hx : X ⊆ {i | e < s i}) (hd : IsClub D)
    (ht : HasTrueCofinality (frame (fun i : X => a i.val) U) (length ν)) :
    IsLeast {ρ : Cardinal.{u} |
      ∃ H : Set (Section (fun i : X => a i.val)), #H = ρ ∧ ProjectionCaps F X U D H} ν := by
  obtain ⟨w⟩ := ht.hasScaleWitness
  let g : Point ν → Section (fun i : X => a i.val) := w.seq
  have hc : ProjectionCaps F X U D (range g) := by
    intro α _
    obtain ⟨b,hb⟩ := w.cofinal (fun i => F α i.val)
    exact ⟨g b,mem_range_self b,hb⟩
  refine ⟨⟨range g,le_antisymm (mk_range_le.trans_eq (mk_ord_toType _))
    (p.caps_lower hx hd ht hc),hc⟩,?_⟩
  rintro ρ ⟨H,rfl,hH⟩
  exact p.caps_lower hx hd ht hH

/-- Choosing the club after the covering family does not lower the cost. -/
theorem StationaryProjection.club_caps_cost (p : StationaryProjection s F e)
    (hx : X ⊆ {i | e < s i})
    (ht : HasTrueCofinality (frame (fun i : X => a i.val) U) (length ν)) :
    IsLeast {ρ : Cardinal.{u} |
      ∃ H : Set (Section (fun i : X => a i.val)), #H = ρ ∧
        ∃ D, IsClub D ∧ ProjectionCaps F X U D H} ν := by
  obtain ⟨H,hH,hc⟩ := (p.caps_cost hx IsClub.univ ht).1
  refine ⟨⟨H,hH,univ,IsClub.univ,hc⟩,?_⟩
  rintro ρ ⟨B,rfl,D,hd,hB⟩
  exact p.caps_lower hx hd ht hB

/-- A narrow cover on just one club detects a low reading for this
particular law. The witness to true cofinality is obtained on that law,
not on a thinning or on a different ultrafilter. -/
theorem StationaryProjection.low_iff (p : StationaryProjection s F e)
    (hx : X ⊆ {i | e < s i}) (hr : ∀ i, (a i).IsRegular)
    (hu : U.IsUltrafilterDual) (ζ : Cardinal.{u}) :
    (∃ ν < ζ, HasTrueCofinality (frame (fun i : X => a i.val) U) (length ν)) ↔
      ∃ H : Set (Section (fun i : X => a i.val)), #H < ζ ∧
        ∃ D, IsClub D ∧ ProjectionCaps F X U D H := by
  constructor
  · rintro ⟨ν,hν,ht⟩
    obtain ⟨H,hH,hc⟩ := (p.club_caps_cost hx ht).1
    exact ⟨H,hH.trans_lt hν,hc⟩
  rintro ⟨H,hH,D,hd,hc⟩
  obtain ⟨ν,_,ht⟩ := ultra_tcf_indexed (a := fun i : X => a i.val) (fun i => hr i.val) hu
  exact ⟨ν,(p.caps_lower hx hd ht hc).trans_lt hH,ht⟩

/-- At a fixed ultrafilter, stationarily many indices escape every member
of any prescribed small family simultaneously. The large comparison sets
for different caps are not required to be equal. -/
theorem StationaryProjection.escape (p : StationaryProjection s F e)
    (hx : X ⊆ {i | e < s i}) (hu : U.IsUltrafilterDual)
    (ht : HasTrueCofinality (frame (fun i : X => a i.val) U) (length ν))
    (hs : #H < ν) :
    PcfProject.Stationary {α | ∀ g ∈ H, U.Eventually fun i => g i < F α i.val} := by
  have hn : ¬ (frame (fun i : X => a i.val) U).IsCofinalFamily (fun g : H => g.val) :=
    fun hc => hs.not_ge ((mk_length_level ν).symm.trans_le
      (ht.cardinal_le_of_cofinalFamily (fun g : H => g.val) hc))
  change ¬ ∀ v : Section (fun i : X => a i.val), ∃ g : H,
    U.Eventually (fun i => v i ≤ g.val i) at hn
  push Not at hn
  obtain ⟨v,hv⟩ := hn
  refine PcfProject.stationary_mono ?_ (p X hx v)
  intro α hα g hg
  exact U.eventually_mono
    ((hu.eventually_or_eventually_not (fun i => v i ≤ g i)).resolve_left (hv ⟨g,hg⟩))
    fun i hi => (lt_of_not_ge hi).trans (hα i)

/-- Distinct histories on a club are at least as numerous as each
possible cofinality, including the maximum when it is attained. -/
theorem StationaryProjection.history_lower (p : StationaryProjection s F e)
    (hx : X ⊆ {i | e < s i}) (hd : IsClub D)
    (hν : Possible (fun i : X => a i.val) ν) :
    ν ≤ #((fun α => (fun i : X => F α i.val)) '' D) := by
  obtain ⟨_,U,_,ht⟩ := hν
  apply p.caps_lower hx hd ht
  exact fun α hα => ⟨_,mem_image_of_mem _ hα,U.eventually_of_forall fun _ => le_rfl⟩

end Local

end InfinitaryCombinatorics.PCF

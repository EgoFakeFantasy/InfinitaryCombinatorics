import InfinitaryCombinatorics.PCF.ClubGuess

/-!
# Shelah's trichotomy for ordinal functions

Kojman–Shelah, *Fallen Cardinals*, Theorem 1.5 (Sh:720). The proof uses
the projection method of Abraham–Magidor, *Cardinal Arithmetic*, §2,
especially Theorems 2.13 and 2.15 and Exercise 2.27. The index of the
sequence can be any linear order of sufficiently large cofinality.

This concerns strict comparison off an ideal-small set. It is distinct
from both the directedness alternatives for products of regular cardinals
and goodness of a point on a tail scale. No completeness of the ideal or
power-set gap is assumed. The bad alternative uses **one** ultrafilter
for the entire sequence; the bad and ugly alternatives need not be
mutually exclusive.
-/

namespace InfinitaryCombinatorics.PCF.OrdinalProduct
open Cardinal Set PcfProject
universe u

variable {I X : Type u}

/-- Pointwise strict comparison outside a small set. -/
def LtMod (J : Ideal I) (g h : I → Ordinal.{u}) : Prop :=
  J.Eventually fun i => g i < h i

def Increasing [LinearOrder X] (J : Ideal I) (f : X → I → Ordinal.{u}) : Prop :=
  ∀ ⦃x y⦄, x < y → LtMod J (f x) (f y)

def Upper (J : Ideal I) (f : X → I → Ordinal.{u}) (h : I → Ordinal.{u}) : Prop :=
  ∀ x, LtMod J (f x) h

/-- Exactness, with strict inequalities on both sides. -/
def ExactUpper (J : Ideal I) (f : X → I → Ordinal.{u}) (h : I → Ordinal.{u}) : Prop :=
  Upper J f h ∧ ∀ g, LtMod J g h → ∃ x, LtMod J g (f x)

/-- The cofinality bound holds everywhere, not merely modulo the ideal. -/
def Good (J : Ideal I) (f : X → I → Ordinal.{u}) (κ : Cardinal.{u}) : Prop :=
  ∃ h, ExactUpper J f h ∧ ∀ i, κ ≤ (h i).cof

/-- The bad alternative, with coordinate sets of size strictly below κ.
At κ = |I|⁺ this is the bound |S(i)| ≤ |I|. -/
def Chaotic (J : Ideal I) (f : X → I → Ordinal.{u}) (κ : Cardinal.{u}) : Prop :=
  ∃ (S : I → Set Ordinal.{u}) (U : Ideal I),
    (∀ i, #(S i) < lift.{u+1} κ) ∧ U.IsUltrafilterDual ∧ Ideal.Le J U ∧
    ∀ x, ∃ (g : I → Ordinal.{u}) (y : X), (∀ i, g i ∈ S i) ∧
      LtMod U (f x) g ∧ LtMod U g (f y)

/-- The increasing family of comparison sets fails to stabilize modulo J. -/
def Ugly [LinearOrder X] (J : Ideal I) (f : X → I → Ordinal.{u}) : Prop :=
  ∃ g : I → Ordinal.{u}, ∀ x, ∃ y > x,
    ¬ J.Small (fun i => g i < f y i ∧ ¬ g i < f x i)

variable {J : Ideal I} {f : X → I → Ordinal.{u}} {κ : Cardinal.{u}}

/-- Round one ordinal up to the next entry of the grid, allowing equality.
Only applied where some grid entry is at least the given ordinal. -/
noncomputable def project (S : Set Ordinal.{u}) (a : Ordinal.{u}) :=
  sInf {b | b ∈ S ∧ a ≤ b}

theorem project_spec {S : Set Ordinal.{u}} {a : Ordinal.{u}} (h : ∃ b ∈ S, a ≤ b) :
    project S a ∈ S ∧ a ≤ project S a :=
  csInf_mem (s := {b | b ∈ S ∧ a ≤ b}) h

theorem project_le {S : Set Ordinal.{u}} {a b : Ordinal.{u}} (hb : b ∈ S) (h : a ≤ b) :
    project S a ≤ b :=
  csInf_le' (s := {t | t ∈ S ∧ a ≤ t}) ⟨hb, h⟩

/-- Bounding projection property, in the everywhere-defined grid form. -/
def Projects (J : Ideal I) (f : X → I → Ordinal.{u}) (κ : Cardinal.{u}) : Prop :=
  ∀ S : I → Set Ordinal.{u}, (∀ i, #(S i) < lift.{u+1} κ) →
    (∀ x i, ∃ b ∈ S i, f x i ≤ b) →
    ∃ x, Upper J f (fun i => project (S i) (f x i))

private theorem small_range {Y : Type u} (d : Y → Ordinal.{u}) (h : #Y < κ) :
    #(range d) < lift.{u+1} κ := by
  have hm := mk_range_le_lift (f := d)
  rw [Cardinal.lift_id'.{u,u+1}] at hm
  exact hm.trans_lt (lift_lt.mpr h)

/-- Adjoining a ceiling preserves the strict grid-size bound. -/
theorem small_insert (hk : ℵ₀ ≤ κ) {S : Set Ordinal.{u}}
    (hs : #S < lift.{u+1} κ) (a : Ordinal.{u}) :
    #(insert a S : Set Ordinal.{u}) < lift.{u+1} κ := by
  have hi : ℵ₀ ≤ lift.{u+1} κ := by
    rw [← Cardinal.lift_aleph0.{u+1,u}, lift_le]
    exact hk
  exact mk_insert_le.trans_lt (add_lt_of_lt hi hs (one_lt_aleph0.trans_le hi))

private theorem small_pair (hk : ℵ₀ ≤ κ) (a b : Ordinal.{u}) :
    #({a, b} : Set Ordinal.{u}) < lift.{u+1} κ := by
  apply small_insert hk
  rw [mk_singleton, ← Cardinal.lift_one.{u,u+1}, lift_lt]
  exact one_lt_aleph0.trans_le hk

private noncomputable def ceiling (f : X → I → Ordinal.{u}) (i : I) :=
  ⨆ x, f x i + 1

private theorem ceiling_le (f : X → I → Ordinal.{u}) (x : X) (i : I) :
    f x i ≤ ceiling f i := (Ordinal.lt_iSup_add_one (fun y => f y i) x).le

/-- A family of size below the cofinality has a strict common upper bound. -/
theorem bound_family {Y : Type u} [LinearOrder X] (h : #Y < Order.cof X) (d : Y → X) :
    ∃ x, ∀ y, d y < x := by
  by_contra! hn
  have hc : IsCofinal (range d) := by
    intro x
    obtain ⟨y, hy⟩ := hn x
    exact ⟨d y, mem_range_self y, hy⟩
  exact h.not_ge ((Order.cof_le hc).trans mk_range_le)

section Linear
variable [LinearOrder X]

/-- Under monotonicity the trace at the stabilization stage contains
every earlier or later trace, modulo J. -/
theorem stabilizes_of_not_ugly (inc : Increasing J f) (hu : ¬ Ugly J f)
    (g : I → Ordinal.{u}) :
    ∃ y, ∀ z, J.Eventually fun i => g i < f z i → g i < f y i := by
  classical
  have h : ¬ ∀ x, ∃ y > x, ¬ J.Small (fun i => g i < f y i ∧ ¬ g i < f x i) :=
    fun w => hu ⟨g, w⟩
  push Not at h
  obtain ⟨y, hy⟩ := h
  refine ⟨y, fun z => ?_⟩
  rcases lt_trichotomy z y with h | rfl | h
  · exact J.eventually_mono (inc h) fun _ hi ht => ht.trans hi
  · exact J.eventually_of_forall fun _ ht => ht
  · exact J.subset_small (hy z h) fun _ hi =>
      ⟨(Classical.not_imp.mp hi).1, le_of_not_gt (Classical.not_imp.mp hi).2⟩

/-- The one-sided obstruction in `Ugly` is exactly failure of eventual
equality of the comparison sets modulo J. -/
theorem not_ugly_iff (inc : Increasing J f) :
    ¬ Ugly J f ↔ ∀ g : I → Ordinal.{u}, ∃ x, ∀ y ≥ x,
      J.Eventually fun i => (g i < f y i ↔ g i < f x i) := by
  constructor
  · intro hu g
    obtain ⟨x, hx⟩ := stabilizes_of_not_ugly inc hu g
    refine ⟨x, fun y hy => ?_⟩
    rcases hy.eq_or_lt with rfl | hlt
    · exact J.eventually_of_forall fun _ => Iff.rfl
    exact J.eventually_mono (J.eventually_and (hx y) (inc hlt))
      fun _ h => ⟨h.1, fun h' => h'.trans h.2⟩
  · rintro ht ⟨g, hg⟩
    obtain ⟨x, hx⟩ := ht g
    obtain ⟨y, hy, hn⟩ := hg x
    exact hn (J.subset_small (hx y hy.le) fun _ h e => h.2 (e.mp h.1))

/-- An ultrafilter sees each comparison set as either zero or one. -/
theorem not_ugly_of_ultra [Nonempty X] (hJ : J.IsUltrafilterDual) : ¬ Ugly J f := by
  rintro ⟨g, hg⟩
  by_cases h : ∃ x, J.Eventually fun i => g i < f x i
  · obtain ⟨x, hx⟩ := h
    obtain ⟨_, _, hn⟩ := hg x
    exact hn (J.subset_small hx fun _ hi => hi.2)
  · obtain ⟨y, _, hn⟩ := hg (Classical.arbitrary X)
    have he := (hJ.eventually_or_eventually_not (fun i => g i < f y i)).resolve_left
      (fun hy => h ⟨y, hy⟩)
    exact hn (J.subset_small he fun _ hi h' => h' hi.1)

/-- Extend the dual filter by a positive, decreasing-modulo-J chain.
The chosen ultrafilter sees every member, without any limit-stage
completeness requirement. -/
theorem ultra_of_decreasing [Nonempty X] (V : X → I → Prop)
    (pos : ∀ x, ¬ J.Small (V x))
    (dec : ∀ x y, x ≤ y → J.Eventually fun i => V y i → V x i) :
    ∃ U : Ideal I, U.IsUltrafilterDual ∧ Ideal.Le J U ∧ ∀ x, U.Eventually (V x) := by
  classical
  apply exists_ultrafilterDual_ideal_extending_family J (fun x i => ¬ V x i)
  intro s
  obtain ⟨y, hy⟩ : ∃ y, ∀ x ∈ s, x ≤ y := by
    rcases s.eq_empty_or_nonempty with he | hn
    · exact ⟨Classical.arbitrary X, by simp [he]⟩
    obtain ⟨y, _, h⟩ := s.exists_max_image id hn
    exact ⟨y, h⟩
  rw [J.extendBy_isProper_iff_not_eventually]
  intro h
  have hs := (J.finset_small_iff s (fun x i => ¬ (V y i → V x i))).mpr
    (fun x hx => dec x y (hy x hx))
  apply pos y
  apply J.subset_small (J.union_small h hs)
  intro i hi
  by_cases h' : ∃ x ∈ s, ¬ V x i
  · obtain ⟨x, hx, hn⟩ := h'
    exact Or.inr ⟨x, hx, fun z => hn (z hi)⟩
  · exact Or.inl h'

/-- A nonbounding grid gives a single ultrafilter witness to chaos,
unless one of its rounded rows already gives instability. -/
theorem projects_of_not_chaotic_not_ugly [Nonempty X] [NoMaxOrder X]
    (inc : Increasing J f) (hb : ¬ Chaotic J f κ) (hu : ¬ Ugly J f) :
    Projects J f κ := by
  classical
  intro S hs ht
  let p (x : X) (i : I) := project (S i) (f x i)
  have hproj (x : X) (i : I) : p x i ∈ S i ∧ f x i ≤ p x i :=
    project_spec (ht x i)
  choose t ht' using fun x => stabilizes_of_not_ugly inc hu (p x)
  let V (x : X) (i : I) := p x i < f (t x) i
  by_contra hn
  have pos (x : X) : ¬ J.Small (V x) := by
    intro h
    apply hn
    refine ⟨x, fun y => ?_⟩
    obtain ⟨z, hz⟩ := exists_gt y
    apply J.subset_small (J.union_small h (J.eventually_and (inc hz) (ht' x z)))
    intro i hi
    exact or_iff_not_imp_right.mpr fun hh =>
      (not_not.mp hh).2 ((le_of_not_gt hi).trans_lt (not_not.mp hh).1)
  have dec (x y : X) (h : x ≤ y) :
      J.Eventually fun i => V y i → V x i := by
    rcases h.eq_or_lt with rfl | hlt
    · exact J.eventually_of_forall fun _ hi => hi
    refine J.eventually_mono (J.eventually_and (inc hlt) (ht' x (t y))) fun i hi hy => ?_
    exact hi.2 ((project_le (hproj y i).1 (hi.1.le.trans (hproj y i).2)).trans_lt hy)
  obtain ⟨U, hU, hle, hv⟩ := ultra_of_decreasing V pos dec
  apply hb
  refine ⟨S, U, hs, hU, hle, fun x => ?_⟩
  obtain ⟨y, hy⟩ := exists_gt x
  exact ⟨p y, t y, fun i => (hproj y i).1,
    hle _ (J.eventually_mono (inc hy) fun i hi => hi.trans_le (hproj y i).2), hv y⟩

end Linear

/-- Least among all strict upper bounds, for the nonstrict reduced order. -/
def LeastUpper (J : Ideal I) (f : X → I → Ordinal.{u}) (h : I → Ordinal.{u}) : Prop :=
  Upper J f h ∧ ∀ g, Upper J f g → J.Eventually fun i => h i ≤ g i

/-- In one coordinate, the set of all later candidates already has a
least eligible value, if it has any. This lets us stop the recursion at
a common stage without taking a union of exceptional sets in J. -/
private theorem least_eligible {Y : Type u} [Nonempty Y] (d : Y → Ordinal.{u})
    (b : Ordinal.{u}) :
    ∃ y, ∀ z, b ≤ d z → b ≤ d y ∧ d y ≤ d z := by
  classical
  by_cases he : ∃ z, b ≤ d z
  · obtain ⟨z, hz⟩ := he
    obtain ⟨_, ⟨⟨y, rfl⟩, hy⟩, hm⟩ :=
      Ordinal.lt_wf.has_min (range d ∩ Ici b) ⟨d z, mem_range_self _, hz⟩
    exact ⟨y, fun w hw => ⟨hy, le_of_not_gt (hm _ ⟨mem_range_self w, hw⟩)⟩⟩
  · exact ⟨Classical.arbitrary Y, fun w hw => (he ⟨w, hw⟩).elim⟩

/-- Abraham–Magidor 2.13, first step. At each of |I|⁺ stages project onto
the preceding candidates and add an upper bound defeating that projection.
A single late row and one least eligible value per coordinate suffice to
contradict the construction. -/
theorem Projects.least_upper [Infinite I] [LinearOrder X] (hp : Projects J f κ)
    (inc : Increasing J f) (hk : #I < κ) (hx : Order.succ #I < Order.cof X) :
    ∃ h, LeastUpper J f h := by
  classical
  by_contra hn
  let D := Point (Order.succ #I)
  letI := point_nonempty (isRegular_succ (aleph0_le_mk I))
  let grid (x : D) (prev : ∀ y, y < x → I → Ordinal.{u}) (i : I) :=
    insert (ceiling f i) (range fun y : Iio x => prev y.val y.property i)
  have step (x : D) (prev : ∀ y, y < x → I → Ordinal.{u}) :
      ∃ g, Upper J f g ∧ ∃ a, ¬ J.Eventually fun i =>
        project (grid x prev i) (f a i) ≤ g i := by
    have hsize : #(Iio x) < κ := (Order.lt_succ_iff.mp (initial_small x)).trans_lt hk
    obtain ⟨a, ha⟩ := hp (grid x prev)
      (fun _ => small_insert ((aleph0_le_mk I).trans hk.le) (small_range _ hsize) _)
      (fun b i => ⟨_, mem_insert _ _, ceiling_le f b i⟩)
    by_contra hn'
    exact hn ⟨_, ha, fun g hg => Classical.byContradiction fun hh => hn' ⟨g, hg, a, hh⟩⟩
  let g : D → I → Ordinal.{u} :=
    wellFounded_lt.fix fun x prev => (step x prev).choose
  have hstep (x : D) : Upper J f (g x) ∧ ∃ a, ¬ J.Eventually fun i =>
      project (grid x (fun y _ => g y) i) (f a i) ≤ g x i := by
    have he : g x = (step x (fun y _ => g y)).choose := WellFounded.fix_eq _ _ _
    rw [he]
    exact (step x (fun y _ => g y)).choose_spec
  choose a ha using fun x => (hstep x).2
  obtain ⟨b, hb⟩ := bound_family ((mk_ord_toType _).trans_lt hx) a
  choose c hc using fun i => least_eligible (fun x => g x i) (f b i)
  obtain ⟨x, hx'⟩ := strict_bound (isRegular_succ (aleph0_le_mk I)) (Order.lt_succ _) c
  apply ha x
  exact J.eventually_mono (J.eventually_and (inc (hb x)) ((hstep x).1 b)) fun i hi => by
    obtain ⟨h₁, h₂⟩ := hc i x hi.2.le
    have hm : g (c i) i ∈ grid x (fun y _ => g y) i :=
      Or.inr ⟨⟨c i, hx' i⟩, rfl⟩
    exact (project_le hm (hi.1.le.trans h₁)).trans h₂

/-- Projection on pairs suffices to upgrade the least bound to exactness. -/
theorem LeastUpper.exact_of_projects {h : I → Ordinal.{u}} (hl : LeastUpper J f h)
    (hk : ℵ₀ ≤ κ) (hp : Projects J f κ) : ExactUpper J f h := by
  refine ⟨hl.1, fun g hg => ?_⟩
  let S (i : I) : Set Ordinal.{u} := {ceiling f i, g i}
  obtain ⟨x, hx⟩ := hp S (fun _ => small_pair hk _ _)
    (fun y i => ⟨_, mem_insert _ _, ceiling_le f y i⟩)
  refine ⟨x, J.eventually_mono (J.eventually_and hg (hl.2 _ hx)) fun i hi =>
    lt_of_not_ge fun he => ?_⟩
  exact hi.1.not_ge (hi.2.trans (project_le (S := S i) (by simp [S]) he))

private theorem coordinate_grid (a : Ordinal.{u}) (hk : ℵ₀ ≤ κ) :
    ∃ S : Set Ordinal.{u}, #S < lift.{u+1} κ ∧
      (a.cof < κ → ∀ z < a, ∃ b ∈ S, z ≤ b ∧ b < a) := by
  classical
  by_cases hm : a.cof < κ
  · obtain ⟨T, ht, he⟩ := Order.exists_cof_eq (Iio a)
    rw [Ordinal.cof_Iio, ← Ordinal.lift_cof] at he
    refine ⟨Subtype.val '' T, mk_image_le.trans_lt (he.trans_lt (lift_lt.mpr hm)), ?_⟩
    intro _ z hz
    obtain ⟨b, hb, hle⟩ := ht ⟨z, hz⟩
    exact ⟨_, mem_image_of_mem _ hb, hle, b.property⟩
  · exact ⟨∅, by simp [aleph0_pos.trans_le hk], fun h => (hm h).elim⟩

/-- A least bound has large cofinality modulo the ideal: otherwise
project onto short cofinal sets exactly on the failing coordinates. -/
theorem LeastUpper.cof_of_projects {h : I → Ordinal.{u}} (hl : LeastUpper J f h)
    (hk : ℵ₀ ≤ κ) (hp : Projects J f κ) :
    J.Eventually fun i => κ ≤ (h i).cof := by
  choose S hs ht using fun i => coordinate_grid (h i) hk
  let T (i : I) := insert (ceiling f i) (S i)
  obtain ⟨x, hx⟩ := hp T (fun i => small_insert hk (hs i) _)
    (fun y i => ⟨_, mem_insert _ _, ceiling_le f y i⟩)
  refine J.eventually_mono (J.eventually_and (hl.1 x) (hl.2 _ hx)) fun i hi =>
    le_of_not_gt fun hc => ?_
  obtain ⟨b, hb, hz, hlt⟩ := ht i hc _ hi.1
  exact hlt.not_ge (hi.2.trans (project_le (S := T i) (mem_insert_of_mem _ hb) hz))

/-- Modify an exact bound only on an exceptional set. The new cofinality
bound holds on all coordinates, including those ignored by the ideal. -/
theorem ExactUpper.good {h : I → Ordinal.{u}} (he : ExactUpper J f h)
    (hc : J.Eventually fun i => κ ≤ (h i).cof) : Good J f κ := by
  classical
  let b := Order.succ (max ℵ₀ κ)
  have hb : b.IsRegular := isRegular_succ (le_max_left _ _)
  let g (i : I) := if κ ≤ (h i).cof then h i else b.ord
  have eq : J.Eventually fun i => g i = h i :=
    J.eventually_mono hc fun i hi => if_pos hi
  refine ⟨g, ⟨fun x => ?_, fun z hz => ?_⟩, fun i => ?_⟩
  · exact J.eventually_mono (J.eventually_and (he.1 x) eq) fun _ hi => hi.1.trans_eq hi.2.symm
  · exact he.2 z (J.eventually_mono (J.eventually_and hz eq) fun _ hi => hi.1.trans_eq hi.2)
  · unfold g
    split
    · assumption
    · rw [hb.cof_ord]
      exact (le_max_right _ _).trans (Order.le_succ _)

theorem Projects.good [Infinite I] [LinearOrder X] (hp : Projects J f κ)
    (inc : Increasing J f) (hk : #I < κ) (hx : Order.succ #I < Order.cof X) :
    Good J f κ := by
  obtain ⟨h, hh⟩ := hp.least_upper inc hk hx
  have hκ := (aleph0_le_mk I).trans hk.le
  exact (hh.exact_of_projects hκ hp).good (hh.cof_of_projects hκ hp)

/-- Cut the grid off at the exact bound. Its small lower part is
bounded strictly below that bound, simultaneously at every coordinate. -/
theorem Good.projects (hg : Good J f κ) : Projects J f κ := by
  obtain ⟨h, he, hc⟩ := hg
  intro S hs ht
  let T (i : I) := S i ∩ Iio (h i)
  let g (i : I) := sSup (T i)
  have hg' (i) : g i < h i := by
    refine Ordinal.sSup_lt_of_lt_cof (s := T i) ?_ (fun _ h => h.2)
    rw [← Ordinal.lift_cof]
    exact (mk_le_mk_of_subset inter_subset_left).trans_lt
      ((hs i).trans_le (lift_le.mpr (hc i)))
  obtain ⟨x, hx⟩ := he.2 g (J.eventually_of_forall hg')
  refine ⟨x, fun y => J.eventually_mono (J.eventually_and (he.1 y) hx) fun i hi =>
    hi.1.trans_le (le_of_not_gt fun hlt => ?_)⟩
  have hmem : project (S i) (f x i) ∈ T i := ⟨(project_spec (ht x i)).1, hlt⟩
  exact hi.2.not_ge ((project_spec (ht x i)).2.trans
    (le_csSup (show BddAbove (T i) from ⟨h i, fun _ hv => hv.2.le⟩) hmem))

theorem Projects.not_chaotic (hp : Projects J f κ) (hk : ℵ₀ ≤ κ) :
    ¬ Chaotic J f κ := by
  rintro ⟨S, U, hs, hu, hle, hw⟩
  let T (i : I) := insert (ceiling f i) (S i)
  obtain ⟨x, hx⟩ := hp T (fun i => small_insert hk (hs i) _)
    (fun y i => ⟨_, mem_insert _ _, ceiling_le f y i⟩)
  obtain ⟨g, y, hg, h₁, h₂⟩ := hw x
  have ht := U.eventually_and (U.eventually_and h₁ h₂) (hle _ (hx y))
  apply hu.isProper.not_eventually_false
  exact U.eventually_mono ht fun i hi =>
    (hi.1.2.trans hi.2).not_ge (project_le (S := T i) (mem_insert_of_mem _ (hg i)) hi.1.1.le)

theorem Projects.not_ugly [LinearOrder X] (hp : Projects J f κ) (hk : ℵ₀ ≤ κ) :
    ¬ Ugly J f := by
  rintro ⟨g, hg⟩
  let S (i : I) : Set Ordinal.{u} := {ceiling f i, g i}
  obtain ⟨x, hx⟩ := hp S (fun _ => small_pair hk _ _)
    (fun y i => ⟨_, mem_insert _ _, ceiling_le f y i⟩)
  obtain ⟨y, _, hn⟩ := hg x
  exact hn (J.subset_small (hx y) fun i hi he =>
    hi.1.not_ge (he.le.trans (project_le (S := S i) (by simp [S]) (le_of_not_gt hi.2))))

section Trichotomy
variable [Infinite I] [LinearOrder X]

/-- Characterization by the projection property for a variable threshold. -/
theorem good_iff_projects (inc : Increasing J f)
    (hk : #I < κ) (hx : Order.succ #I < Order.cof X) :
    Good J f κ ↔ Projects J f κ :=
  ⟨Good.projects, fun hp => hp.good inc hk hx⟩

/-- Neither of the obstructions occurs exactly when a high-cofinality
exact upper bound exists. No regularity assumption on κ is needed. -/
theorem good_iff_not_chaotic_not_ugly [Nonempty X] [NoMaxOrder X]
    (inc : Increasing J f) (hk : #I < κ) (hx : Order.succ #I < Order.cof X) :
    Good J f κ ↔ ¬ Chaotic J f κ ∧ ¬ Ugly J f := by
  have h := (aleph0_le_mk I).trans hk.le
  rw [good_iff_projects inc hk hx]
  exact ⟨fun hp => ⟨hp.not_chaotic h, hp.not_ugly h⟩,
    fun h => projects_of_not_chaotic_not_ugly inc h.1 h.2⟩

theorem trichotomy [Nonempty X] [NoMaxOrder X] (inc : Increasing J f)
    (hk : #I < κ) (hx : Order.succ #I < Order.cof X) :
    Good J f κ ∨ Chaotic J f κ ∨ Ugly J f := by
  by_cases hb : Chaotic J f κ
  · exact Or.inr (Or.inl hb)
  by_cases hu : Ugly J f
  · exact Or.inr (Or.inr hu)
  exact Or.inl ((good_iff_not_chaotic_not_ugly inc hk hx).mpr ⟨hb, hu⟩)

end Trichotomy

/-- Shelah's trichotomy, with the original |I| and |I|⁺ thresholds.
See Kojman–Shelah, *Fallen Cardinals*, Theorem 1.5. -/
theorem shelah_trichotomy [Infinite I] {θ : Cardinal.{u}} (hr : θ.IsRegular)
    (hs : Order.succ #I < θ) {d : Point θ → I → Ordinal.{u}} (inc : Increasing J d) :
    Good J d (Order.succ #I) ∨ Chaotic J d (Order.succ #I) ∨ Ugly J d := by
  letI := point_nonempty hr
  letI := Cardinal.noMaxOrder hr.aleph0_le
  apply trichotomy inc (Order.lt_succ _)
  exact hs.trans_eq ((Ordinal.cof_toType _).trans hr.cof_ord).symm


/-- The reduced-order step of Kojman–Shelah, Lemma 2.11. Suppose the
left side of an unfilled cut is cofinal above |I|, the right side has no
first point, and every small coordinate grid misses some interval across
the cut. Its left cofinality must then be |I|⁺. The gap and avoidance
hypotheses are internal to the reduced product; no forcing hypothesis
is used here. -/
theorem cof_eq_succ_of_cut [Infinite I] [LinearOrder X] [Nonempty X] [NoMaxOrder X]
    {Y : Type u} {r : Y → I → Ordinal.{u}} (hJ : J.IsUltrafilterDual)
    (inc : Increasing J f) (hc : #I < Order.cof X) (right : ∀ y, Upper J f (r y))
    (cut : ∀ g, (∃ x, LtMod J g (f x)) ∨ ∃ y, LtMod J (r y) g)
    (avoid : ∀ S : I → Set Ordinal.{u}, (∀ i, #(S i) ≤ lift.{u+1} #I) →
      ∃ x y, J.Eventually fun i => ∀ a ∈ S i, f x i < a → ¬ a < r y i) :
    Order.cof X = Order.succ #I := by
  refine le_antisymm (le_of_not_gt fun hx => ?_) (Order.succ_le_iff.mpr hc)
  rcases trichotomy inc (Order.lt_succ _) hx with ⟨g, he, _⟩ | ⟨S, U, hs, hu, hle, hw⟩ | h
  · rcases cut g with ⟨x, h⟩ | ⟨y, h⟩
    · exact hJ.isProper.not_eventually_false (J.eventually_mono
        (J.eventually_and h (he.1 x)) fun _ hi => hi.1.asymm hi.2)
    · obtain ⟨x, hx⟩ := he.2 _ h
      exact hJ.isProper.not_eventually_false (J.eventually_mono
        (J.eventually_and hx (right y x)) fun _ hi => hi.1.asymm hi.2)
  · obtain ⟨x, y, h⟩ := avoid S (fun i => by
      simpa only [Cardinal.lift_succ, Order.lt_succ_iff] using hs i)
    obtain ⟨g, z, hg, h₁, h₂⟩ := hw x
    exact hu.isProper.not_eventually_false (U.eventually_mono
      (U.eventually_and (hle _ h)
        (U.eventually_and h₁ (U.eventually_and h₂ (hle _ (right y z)))))
      fun i hi => hi.1 _ (hg i) hi.2.1 (hi.2.2.1.trans hi.2.2.2))
  · exact not_ugly_of_ultra hJ h

end InfinitaryCombinatorics.PCF.OrdinalProduct

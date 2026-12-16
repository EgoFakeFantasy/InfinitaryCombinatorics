import InfinitaryCombinatorics.PCF.PrescribedPpCuts
import InfinitaryCombinatorics.PCF.Sh805.NormalBounds

/-!
# Local club tests for positive rows and the terminal slot

The local cut is an initial segment with its own cofinality.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

section LocalRowInputs

variable {δ μ τ ν κ : Cardinal.{u}} {k b : Point δ → Cardinal.{u}}
  {i j : Point δ} {E Q T S C : Set (Point δ)} {U : Ideal (Point δ)}
  {V : Point δ → Ideal (Point δ)} {G : Cardinal.{u} → Set (Point δ × ℕ)}
  {n m : ℕ} {D : Set (Iio i)} {I : Type u} {K : Ideal I} {e : I → Point δ} {v : I → ℕ}
  {F : Cardinal.{u} → Cardinal.{u}}

/-- Work on a common support, which need not itself be a club.
The output addresses in the pure-row test range over the whole input. -/
structure CutRowData (k : Point δ → Cardinal.{u}) (μ : Cardinal.{u})
    (G : Cardinal.{u} → Set (Point δ × ℕ)) (C : Set (Point δ)) : Prop where
  singular : μ.IsSingular
  uncountable : ℵ₀ < δ
  large : ∀ j, δ < k j
  below : ∀ j, k j < μ
  strict : StrictMono k
  continuous : ContinuousBelow k
  vertical : ∀ j, pseudopower (omegaStep (k j)) = Order.succ (omegaStep (k j))
  rows : ∀ n : ℕ, ∀ ρ < μ, OnSupport (fun j => finStep (k j) (n+1)) C ρ →
    ρ ∈ range (fun j => finStep (k j) (n+1))
  system : JechSystem (rowArray k) G

theorem CutRowData.aleph (h : CutRowData k μ G C) (j : Point δ) :
    ℵ₀ ≤ k j := (h.uncountable.trans (h.large j)).le

theorem CutRowData.size (h : CutRowData k μ G C) (j : Point δ) :
    #(Point δ) < k j := (mk_ord_toType _).trans_lt (h.large j)

end LocalRowInputs

section LocalRowBounds

variable {δ μ τ ν κ : Cardinal.{u}} {k b : Point δ → Cardinal.{u}}
  {i j : Point δ} {E Q T S C : Set (Point δ)} {U : Ideal (Point δ)}
  {V : Point δ → Ideal (Point δ)} {G : Cardinal.{u} → Set (Point δ × ℕ)}
  {n m : ℕ} {D : Set (Iio i)} {I : Type u} {K : Ideal I} {e : I → Point δ} {v : I → ℕ}
  {F : Cardinal.{u} → Cardinal.{u}}

theorem CutRowData.below_cut (h : CutRowData k μ G C) (hi : ℵ₀ < Order.cof (Iio i))
    (hl : Order.IsSuccLimit i) (n : ℕ) (hj : j < i) :
    horizontalRow k n j < k i := by
  have hs := h.continuous.singular h.strict hl h.uncountable (h.large i)
  cases n with
  | succ n => exact finStep_lt (h.strict hj) hs (n+1)
  | zero =>
    let a (m : ULift.{u} ℕ) := finStep (k j) m.down
    have hsup : (⨆ m, a m) < k i := iSup_lt_of_lt_cof_ord
      (by simpa only [mk_uLift,mk_nat,lift_aleph0,h.continuous.cof_eq_at h.strict hl] using hi)
      (fun m => finStep_lt (h.strict hj) hs m.down)
    exact hs.isSuccLimit.succ_lt (lt_of_le_of_lt (ciSup_le fun m =>
      le_ciSup (f := a) Cardinal.bddAbove_of_small (ULift.up m)) hsup)

theorem CutRowData.lower (h : CutRowData k μ G C) (hi : ℵ₀ < Order.cof (Iio i))
    (hU : CutLaw C i U) (n : ℕ) (ht : HasTrueCofinality (frame (horizontalRow k n) U) (length ν)) :
    horizontalRow k n i ≤ ν := by
  have hl := isSuccLimit_of_mem_strictLimitPoints_univ
    (strictLimitPoints_mono (subset_univ C) hU.strict_limit)
  cases n with
  | zero =>
    exact hU.lower_terminal_of_uncountable h.singular h.uncountable h.large h.below
      h.continuous h.strict hU.strict_limit hi.ne' h.vertical h.rows ht
  | succ n =>
    exact hU.pure h.singular h.aleph h.below h.continuous h.strict hl
      (h.continuous.singular h.strict hl h.uncountable (h.large i)) h.rows n ht

end LocalRowBounds

section LocalRowWitness

variable {δ μ τ ν κ : Cardinal.{u}} {k b : Point δ → Cardinal.{u}}
  {i j : Point δ} {E Q T S C : Set (Point δ)} {U : Ideal (Point δ)}
  {V : Point δ → Ideal (Point δ)} {G : Cardinal.{u} → Set (Point δ × ℕ)}
  {n m : ℕ} {D : Set (Iio i)} {I : Type u} {K : Ideal I} {e : I → Point δ} {v : I → ℕ}
  {F : Cardinal.{u} → Cardinal.{u}}

noncomputable def cutRowHeight : ℕ → Cardinal.{u} → Cardinal.{u}
  | 0 => fun x => Order.succ (omegaStep x)
  | n+1 => fun x => finStep x (n+1)

theorem cutRowHeight_normal (n : ℕ) : NormalHeight (cutRowHeight.{u} n) := by
  cases n with
  | zero => exact NormalHeight.base.block.succ
  | succ n => exact NormalHeight.base.finite (n+1)

theorem cutRowHeight_eq (k : Point δ → Cardinal.{u}) (n : ℕ) (j : Point δ) :
    cutRowHeight n (k j) = horizontalRow k n j := by cases n <;> rfl

theorem CutRowData.realize (h : CutRowData k μ G C) (hi : ℵ₀ < Order.cof (Iio i))
    (hs : S ⊆ C) (href : ReflectsAt S i) (n : ℕ) :
    ∃ U, CutLaw S i U ∧ HasTrueCofinality (frame (horizontalRow k n) U)
      (length (horizontalRow k n i)) := by
  have hl := isSuccLimit_of_mem_strictLimitPoints_univ
    (strictLimitPoints_mono (subset_univ S)
      (initial_acc (one_lt_aleph0.trans hi) (stationary_isCofinal href)))
  obtain ⟨U,hU,ν,hv,ht⟩ := (cutRowHeight_normal n).at_reflection h.uncountable h.size
    h.strict h.continuous hi href (b := horizontalRow k n)
    (fun j => ⟨rowArray_regular h.aleph (j,n),PeakReadings.point_size h.aleph h.size (j,n)⟩)
    (fun j hj => ⟨base_lt_horizontalRow k n j,h.below_cut hi hl n hj,(cutRowHeight_eq k n j).ge⟩)
  rw [cutRowHeight_eq] at hv
  exact ⟨U,hU,le_antisymm hv (h.lower hi (hU.enlarge hs) n ht) ▸ ht⟩

end LocalRowWitness

section LocalRowClub

variable {δ μ τ ν κ : Cardinal.{u}} {k b : Point δ → Cardinal.{u}}
  {i j : Point δ} {E Q T S C : Set (Point δ)} {U : Ideal (Point δ)}
  {V : Point δ → Ideal (Point δ)} {G : Cardinal.{u} → Set (Point δ × ℕ)}
  {n m : ℕ} {D : Set (Iio i)} {I : Type u} {K : Ideal I} {e : I → Point δ} {v : I → ℕ}
  {F : Cardinal.{u} → Cardinal.{u}}

def cutSlice (C : Set (Point δ)) (i : Point δ) (D : Set (Iio i)) : Set (Point δ) :=
  {j ∈ C | ∃ h : j < i, (⟨j,h⟩ : Iio i) ∈ D}

structure FrozenTrace (k : Point δ → Cardinal.{u}) (G : Cardinal.{u} → Set (Point δ × ℕ))
    (C : Set (Point δ)) (i : Point δ) (D : Set (Iio i)) : Prop where
  uncountable : ℵ₀ < Order.cof (Iio i)
  club : IsClub D
  read : ∀ j ∈ cutSlice C i D, ∀ n : ℕ, (j,n) ∈ G (horizontalRow k n i)

theorem CutRowData.local_club (h : CutRowData k μ G C) (hi : ℵ₀ < Order.cof (Iio i)) :
    ∃ D : Set (Iio i), FrozenTrace k G C i D := by
  have one (n : ℕ) : ∃ L : Set (Iio i), IsClub L ∧
      ∀ j ∈ L, j.val ∈ C → (j.val,n) ∈ G (horizontalRow k n i) := by
    let Y := {j ∈ C | (j,n) ∉ G (horizontalRow k n i)}
    have hn : ¬ ReflectsAt Y i := by
      intro href
      obtain ⟨U,hU,ht⟩ := h.realize (S := Y) hi (fun _ hj => hj.1) href n
      have he := ((h.system.readout_iff (rowArray_regular h.aleph)
        (rowArray_progressive h.aleph h.size) (PeakReadings.point_size h.aleph h.size)
        hU.ultra.1 (fun j => (j,n))).mp ht).1
      exact hU.ultra.1.not_eventually_of_forall_not
        (fun _ hj => hj.1.1.2 hj.2) (U.eventually_and hU.sites he)
    obtain ⟨L,hL,hnot⟩ := (not_stationary_iff_exists_club_avoids _).mp hn
    exact ⟨L,hL,fun j hj hj' => Classical.byContradiction fun h' => hnot j hj ⟨hj',h'⟩⟩
  have hω : Cardinal.lift.{u,0} (#ℕ) < Cardinal.lift.{0,u} (Order.cof (Iio i)) := by
    simpa only [mk_nat,lift_aleph0] using
      (Cardinal.lift_lt.mpr hi : Cardinal.lift.{0,u} ℵ₀ < Cardinal.lift.{0,u} (Order.cof (Iio i)))
  choose L hL hl using one
  refine ⟨⋂ n, L n,hi,IsClub.iInter hi.ne' hω hL,?_⟩
  rintro j ⟨hc,hj,hD⟩ n
  exact hl n ⟨j,hj⟩ (mem_iInter.mp hD n) hc

end LocalRowClub

section InitialClubRestriction

variable {δ μ τ ν κ : Cardinal.{u}} {k b : Point δ → Cardinal.{u}}
  {i j : Point δ} {E Q T S C : Set (Point δ)} {U : Ideal (Point δ)}
  {V : Point δ → Ideal (Point δ)} {G : Cardinal.{u} → Set (Point δ × ℕ)}
  {n m : ℕ} {D : Set (Iio i)} {I : Type u} {K : Ideal I} {e : I → Point δ} {v : I → ℕ}
  {F : Cardinal.{u} → Cardinal.{u}}
  {A H : Set (Point δ)} {g : Point δ → Point δ} {w : Point κ → Point δ}

theorem initial_club_at_accumulation (hA : IsClub A) (ha : i ∈ StrictLimitPoints A) :
    IsClub {j : Iio i | j.val ∈ A} := by
  let e (x : Iio i) := x.val
  have hm : StrictMono e := fun _ _ h => h
  constructor
  · intro S hS hn _ z hl
    change e z ∈ A
    have hsub : e '' S ⊆ A := image_subset_iff.mpr hS
    have hd : DirectedOn (· ≤ ·) (e '' S) := by
      intro p hp q hq
      rcases le_total p q with h|h
      · exact ⟨q,hq,h,le_rfl⟩
      exact ⟨p,hp,le_rfl,h⟩
    refine hA.dirSupClosed hsub (hn.image _) hd ?_
    constructor
    · rintro _ ⟨x,hx,rfl⟩
      exact hm.monotone (hl.1 hx)
    intro b hb
    by_contra! h
    let t : Iio i := ⟨b,lt_trans (show b < z.val from h) z.property⟩
    exact (show t < z from h).not_ge (hl.2 (show t ∈ upperBounds S from
      fun x hx => hb (mem_image_of_mem e hx)))
  intro j
  obtain ⟨x,hx,hj,hl⟩ := ha.2 _ j.property
  exact ⟨⟨x,hl⟩,hx,hj.le⟩

theorem aleph0_le_cof_initial (ha : i ∈ StrictLimitPoints A) :
    ℵ₀ ≤ Order.cof (Iio i) := by
  letI : Nonempty (Iio i) := ⟨⟨ha.1.choose,ha.1.choose_spec⟩⟩
  letI : NoMaxOrder (Iio i) := ⟨fun y => by
    obtain ⟨z,_,hy,hz⟩ := ha.2 _ y.property
    exact ⟨⟨z,hz⟩,hy⟩⟩
  exact Order.aleph0_le_cof

end InitialClubRestriction

section LocalCofinalSites

variable {δ μ τ ν κ : Cardinal.{u}} {k b : Point δ → Cardinal.{u}}
  {i j : Point δ} {E Q T S C : Set (Point δ)} {U : Ideal (Point δ)}
  {V : Point δ → Ideal (Point δ)} {G : Cardinal.{u} → Set (Point δ × ℕ)}
  {n m : ℕ} {D : Set (Iio i)} {I : Type u} {K : Ideal I} {e : I → Point δ} {v : I → ℕ}
  {F : Cardinal.{u} → Cardinal.{u}}
  {A H : Set (Point δ)} {g : Point δ → Point δ} {w : Point κ → Point δ}

theorem ContinuousCut.preserves_initial_cof (hw : ContinuousCut w i)
    {t : Point κ} (ht : Order.IsSuccLimit t) :
    Order.cof (Iio (w t)) = Order.cof (Iio t) := by
  let r : Iio t → Iio (w t) := fun s => ⟨w s.val,hw.normal.strictMono s.property⟩
  have hm : StrictMono r := fun _ _ h => hw.normal.strictMono h
  have hc : IsCofinal (range r) := by
    intro z
    by_contra! hn
    apply (show z.val < w t from z.property).not_ge
    apply hw.normal.mem_lowerBounds_upperBounds_of_isSuccLimit ht
    rintro _ ⟨s,hs,rfl⟩
    exact (show r ⟨s,hs⟩ < z from hn _ (mem_range_self _)).le
  exact (Order.cof_congr_of_strictMono hm hc).symm

/-- This is about the cofinality of each original station, not the
cofinality of its intersection with a chosen set. -/
theorem countable_stations_reflect (hi : ℵ₀ < Order.cof (Iio i)) :
    ReflectsAt {j | Order.cof (Iio j) = ℵ₀} i := by
  intro D hD
  obtain ⟨hr,w,hw⟩ := normal_path_to_cut (κ := Order.cof (Iio i)) (i := i) rfl hi
  letI := point_nonempty hr
  have hp := isClub_preimage_of_isNormal_of_isCofinal hw.into.1 hw.into.2 hi.ne' hD
  obtain ⟨t,ht,hx⟩ := club_cof_point isRegular_aleph0 hr hi hp
  have hl := isSuccLimit_of_mem_strictLimitPoints_univ
    (strictLimitPoints_mono (subset_univ _) hx)
  exact ⟨⟨w t,hw.lt t⟩,(hw.preserves_initial_cof hl).trans ht,
    strictLimitPoints_subset_of_dirSupClosed hp.dirSupClosed hx⟩

end LocalCofinalSites

section FiniteLowScreen

variable {δ μ τ ν γ : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i j : Point δ} {C E T R D : Set (Point δ)} {U : Ideal (Point δ)}
  {B : Cardinal.{u} → Set (Point δ × ℕ)} {n d N : ℕ}
  {P : ℕ → Set (Point δ)} {r f : ℕ → ℕ} {V : Point δ → Ideal (Point δ)}
  {b : Point δ → Cardinal.{u}} {s : Point δ → ULift.{u} ℕ → Cardinal.{u}}
  {F : Set Cardinal.{u}} {Z Y : Set ℕ} {L : Ideal (ULift.{u} ℕ)}
  {K : Ideal (Point δ × ℕ)}
  {A X : Set (Point δ)} {W : Ideal (Point δ)} {a : ULift.{u} ℕ → Cardinal.{u}}
  {x : ℕ → Point δ} {z : ℕ → Set ℕ} {q : ℕ → Cardinal.{u}}
  {Y₀ : ℕ → Set (Point δ)} {a₀ : ℕ → Cardinal.{u}} {d₀ : ℕ}
  {H : ℕ → Point δ → Ideal (Point δ)} {c : ℕ → Point δ → Cardinal.{u}}
  {s₀ : ℕ → Point δ} {κ : Cardinal.{u}} {R₀ : Set (Point δ)}
  {J : Point δ → ℕ → Point δ → Ideal (Point δ)}
  {M : Point δ → ℕ} {Z₀ : Point δ → Ideal (Point δ)}
  {N₀ : Point δ → ℕ} {F₀ : Finset Cardinal.{u}} {e : ℕ → ℕ}

theorem finite_site_tests {α : Type*} {F : Finset α} {P₁ : α → Point δ → Prop}
    (h : ∀ x ∈ F, U.Eventually (P₁ x)) :
    U.Eventually fun j => ∀ x ∈ F, P₁ x j := by
  classical
  induction F using Finset.induction_on with
  | empty => exact U.eventually_of_forall (by simp)
  | @insert b G _ ih =>
    have he := ih (fun x hx => h x (Finset.mem_insert_of_mem hx))
    apply U.eventually_mono (U.eventually_and (h b (Finset.mem_insert_self _ _)) he)
    intro j hj x hx
    rcases Finset.mem_insert.mp hx with rfl|ha
    · exact hj.1
    exact hj.2 x ha

/-- The screen excludes the entire finite list simultaneously. -/
def clearsScreen (B : Cardinal.{u} → Set (Point δ × ℕ)) (F₀ : Finset Cardinal.{u})
    (d n : ℕ) (j : Point δ) : Prop :=
  d ≤ n ∧ ∀ γ ∈ F₀, (j,n+1) ∉ B γ

end FiniteLowScreen

section FirstScreenExit

variable {δ μ τ ν γ : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i j : Point δ} {C E T R D : Set (Point δ)} {U : Ideal (Point δ)}
  {B : Cardinal.{u} → Set (Point δ × ℕ)} {n d N : ℕ}
  {P : ℕ → Set (Point δ)} {r f : ℕ → ℕ} {V : Point δ → Ideal (Point δ)}
  {b : Point δ → Cardinal.{u}} {s : Point δ → ULift.{u} ℕ → Cardinal.{u}}
  {F : Set Cardinal.{u}} {Z Y : Set ℕ} {L : Ideal (ULift.{u} ℕ)}
  {K : Ideal (Point δ × ℕ)}
  {A X : Set (Point δ)} {W : Ideal (Point δ)} {a : ULift.{u} ℕ → Cardinal.{u}}
  {x : ℕ → Point δ} {z : ℕ → Set ℕ} {q : ℕ → Cardinal.{u}}
  {Y₀ : ℕ → Set (Point δ)} {a₀ : ℕ → Cardinal.{u}} {d₀ : ℕ}
  {H : ℕ → Point δ → Ideal (Point δ)} {c : ℕ → Point δ → Cardinal.{u}}
  {s₀ : ℕ → Point δ} {κ : Cardinal.{u}} {R₀ : Set (Point δ)}
  {J : Point δ → ℕ → Point δ → Ideal (Point δ)}
  {M : Point δ → ℕ} {Z₀ : Point δ → Ideal (Point δ)}
  {N₀ : Point δ → ℕ} {F₀ : Finset Cardinal.{u}} {e : ℕ → ℕ}

theorem missing_screen_tail (hk : ∀ j, ℵ₀ ≤ k j)
    (hw : ∀ j, pseudopower (omegaStep (k j)) = Order.succ (omegaStep (k j)))
    (hB : JechSystem (rowArray k) B) (h : ∀ γ ∈ F₀, (j,0) ∉ B γ) (d : ℕ) :
    ∃ a, ∀ n ≥ a, clearsScreen B F₀ d n j := by
  classical
  induction F₀ using Finset.induction_on with
  | empty => exact ⟨d,fun _ hn => ⟨hn,by simp⟩⟩
  | @insert γ F _ ih =>
    obtain ⟨a,ha⟩ := ih (fun _ hm => h _ (Finset.mem_insert_of_mem hm))
    obtain ⟨b,hb⟩ := missing_pure_tail hk hw hB (h γ (Finset.mem_insert_self _ _))
    refine ⟨max a b,?_⟩
    intro n hn
    have ht := ha n ((le_max_left _ _).trans hn)
    refine ⟨ht.1,?_⟩
    intro ρ hρ
    rcases Finset.mem_insert.mp hρ with rfl|hr
    · exact hb n ((le_max_right _ _).trans hn)
    exact ht.2 _ hr

end FirstScreenExit

section CutRowFiniteTest

variable {δ μ τ ν κ : Cardinal.{u}} {k b : Point δ → Cardinal.{u}}
  {i j : Point δ} {E Q T S C : Set (Point δ)} {U : Ideal (Point δ)}
  {V : Point δ → Ideal (Point δ)} {G : Cardinal.{u} → Set (Point δ × ℕ)}
  {n m : ℕ} {D : Set (Iio i)} {I : Type u} {K : Ideal I} {e : I → Point δ} {v : I → ℕ}
  {F : Cardinal.{u} → Cardinal.{u}}
  {A H : Set (Point δ)} {g : Point δ → Point δ} {w : Point κ → Point δ}
  {d : ℕ} {X Y : Set (Point δ)} {l : Point δ} {r : I → Point δ × ℕ}

theorem CutRowData.cut_test (h : CutRowData k μ G C) (i : Point δ) :
    ∃ P : Finset Cardinal.{u}, (∀ γ ∈ P, γ ≤ horizontalRow k 0 i) ∧
      ∀ n, ∃ γ ∈ P, G (horizontalRow k n i) ⊆ G γ := by
  classical
  obtain ⟨m,hm⟩ := omegaStep_tail (h.aleph i) (rowArray_regular h.aleph)
    (rowArray_progressive h.aleph h.size) (h.vertical i)
    (r := fun n => (i,n+1)) (fun _ => rfl) (h.system.generates _)
  let f := fun n => horizontalRow k (n+1) i
  let P := insert (horizontalRow k 0 i) ((Finset.range m).image f)
  have hx : horizontalRow k 0 i ∈ P := Finset.mem_insert_self _ _
  refine ⟨P,?_,?_⟩
  · intro γ hγ
    rcases Finset.mem_insert.mp hγ with rfl|hγ'
    · exact le_rfl
    obtain ⟨n,_,rfl⟩ := Finset.mem_image.mp hγ'
    exact ((finStep_lt_omegaStep (k i) (n+1)).trans (Order.lt_succ _)).le
  rintro (_|n)
  · exact ⟨_,hx,Subset.rfl⟩
  rcases lt_or_ge n m with hn|hn
  · exact ⟨f n,Finset.mem_insert_of_mem (Finset.mem_image.mpr
      ⟨n,Finset.mem_range.mpr hn,rfl⟩),Subset.rfl⟩
  exact ⟨_,hx,h.system.transitive _ _ (hm n hn)⟩

theorem CutRowData.middle_row (h : CutRowData k μ G C)
    (hr : ν.IsRegular) (hl : k j < ν) (hu : ν ≤ horizontalRow k 0 j) :
    ∃ n, ν = horizontalRow k n j := by
  rcases hu.eq_or_lt with he|he
  · exact ⟨0,he⟩
  have hm : ν < omegaStep (k j) := lt_of_le_of_ne (Order.lt_succ_iff.mp he) fun h' =>
    (omegaStep_singular (h.aleph j)).not_isRegular (h' ▸ hr)
  obtain ⟨m,hb⟩ := below_omegaStep hm
  obtain ⟨s,hs⟩ := mem_finStep_interval hl hb.le
  exact ⟨s.val+1,hs⟩

end CutRowFiniteTest

end InfinitaryCombinatorics.PCF

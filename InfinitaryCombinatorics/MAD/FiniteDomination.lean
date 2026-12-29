import InfinitaryCombinatorics.Invariants.Classical
import InfinitaryCombinatorics.MAD.VietorisFI
import InfinitaryCombinatorics.MAD.UltraPseudo

/-!
# Covering Baire space by families which are not finitely dominating

The covering class is used directly. No closure under finite unions
is needed. A family belongs to the class precisely when some free
ultrafilter gives a common strict upper bound.
-/

namespace InfinitaryCombinatorics.Invariants
open Set Cardinal Filter

/-- The pointwise maximum of a finite subfamily eventually dominates
the target. The winning member may vary with the coordinate. -/
def FinitelyDominating (D : Set (ℕ → ℕ)) : Prop :=
  ∀ g : ℕ → ℕ, ∃ F ⊆ D, F.Finite ∧ ∃ N, ∀ n ≥ N, ∃ f ∈ F, g n ≤ f n

def DfinCover (S : Set (Set (ℕ → ℕ))) : Prop :=
  (∀ D ∈ S, ¬ FinitelyDominating D) ∧ ⋃₀ S = Set.univ

/-- The covering number cov(𝒟_fin). -/
noncomputable def covDfin : Cardinal.{0} := minimumSize DfinCover

theorem not_finitelyDominating_iff {D : Set (ℕ → ℕ)} :
    ¬ FinitelyDominating D ↔
      ∃ (q : FreeUltra) (g : ℕ → ℕ), ∀ f ∈ D, {n | f n < g n} ∈ q.val := by
  constructor
  · intro h
    obtain ⟨g,hg⟩ := not_forall.mp h
    let L (f : ℕ → ℕ) := {n | f n < g n}
    have cent : R0.Centered (L '' D) := by
      intro U sub fin _
      obtain ⟨F,inc,hF,rfl⟩ := fin.exists_subset_finite_image_eq sub
      intro bounded
      obtain ⟨N,cap⟩ := bounded.bddAbove
      refine hg ⟨F,inc,hF,N+1,fun n hn => ?_⟩
      by_contra miss
      apply (Nat.not_le_of_lt hn)
      refine cap (mem_iInter₂.mpr ?_)
      rintro _ ⟨f,hf,rfl⟩
      exact lt_of_not_ge fun he => miss ⟨f,hf,he⟩
    obtain ⟨q,hq,large⟩ := centered_free_extension cent
    exact ⟨⟨q,hq⟩,g,fun f hf => large _ (mem_image_of_mem _ hf)⟩
  rintro ⟨q,g,hg⟩ dom
  obtain ⟨F,sub,fin,N,cover⟩ := dom g
  have ok : ∀ᶠ n in (q.val : Filter ℕ), ∀ f ∈ F, f n < g n :=
    fin.eventually_all.mpr fun f hf => hg f (sub hf)
  obtain ⟨n,h,hn⟩ := (ok.and ((eventually_ge_atTop N).filter_mono q.property)).exists
  obtain ⟨f,hf,ge⟩ := cover n hn
  exact (h f hf).not_ge ge

private theorem cover_le_d : ∃ S, DfinCover S ∧ #S ≤ dominatingNumber := by
  obtain ⟨D,dom,card⟩ := exists_minimum_dominating
  let L (g : ℕ → ℕ) := {f | EventuallyLE f g}
  refine ⟨L '' D,⟨?_,eq_univ_of_forall ?_⟩,mk_image_le.trans_eq card⟩
  · rintro _ ⟨g,_,rfl⟩
    let q : FreeUltra := ⟨Ultrafilter.of atTop,Ultrafilter.of_le _⟩
    refine not_finitelyDominating_iff.mpr ⟨q,fun i => g i + 1,?_⟩
    rintro f ⟨N,hN⟩
    exact ((eventually_ge_atTop N).mono fun n hn =>
      Nat.lt_succ_of_le (hN n hn)).filter_mono q.property
  intro f
  obtain ⟨g,hg,le⟩ := dom f
  exact ⟨L g,mem_image_of_mem _ hg,le⟩

theorem exists_minimum_dfinCover : ∃ S, DfinCover S ∧ #S = covDfin := by
  obtain ⟨S,h,_⟩ := cover_le_d
  exact minimumSize_attained ⟨S,h⟩

theorem covDfin_le_dominatingNumber : covDfin ≤ dominatingNumber := by
  obtain ⟨S,h,le⟩ := cover_le_d
  exact (minimumSize_le h).trans le

theorem boundingNumber_le_covDfin : boundingNumber ≤ covDfin := by
  obtain ⟨S,⟨non,cover⟩,card⟩ := exists_minimum_dfinCover
  choose q g hg using fun D : S => not_finitelyDominating_iff.mp (non _ D.property)
  have unbounded : ¬ ∃ f, ∀ u ∈ range g, EventuallyLE u f := by
    rintro ⟨f,hf⟩
    obtain ⟨D,hd,h⟩ := mem_sUnion.mp (show f ∈ ⋃₀ S by rw [cover]; exact mem_univ _)
    let i : S := ⟨D,hd⟩
    obtain ⟨N,le⟩ := hf (g i) (mem_range_self i)
    have ev : ∀ᶠ n in ((q i).val : Filter ℕ), f n < g i n := hg i f h
    obtain ⟨n,lt,hn⟩ := (ev.and ((eventually_ge_atTop N).filter_mono (q i).property)).exists
    exact lt.not_ge (le n hn)
  have lo : boundingNumber ≤ #(range g) := csInf_le' ⟨range g,unbounded,rfl⟩
  exact lo.trans (mk_range_le.trans_eq card)

/-- A small indexed collection of non-finitely-dominating families misses a real. -/
theorem avoid_of_lt_covDfin {ι : Type} (D : ι → Set (ℕ → ℕ))
    (non : ∀ i, ¬ FinitelyDominating (D i)) (size : #ι < covDfin) :
    ∃ f, ∀ i, f ∉ D i := by
  by_contra! cover
  have witness : DfinCover (range D) := by
    refine ⟨?_,eq_univ_of_forall ?_⟩
    · rintro _ ⟨i,rfl⟩
      exact non i
    intro f
    obtain ⟨i,hi⟩ := cover f
    exact ⟨D i,mem_range_self i,hi⟩
  exact size.not_ge ((minimumSize_le witness).trans mk_range_le)

/-- At a prescribed ultrafilter, a gap can begin at any coordinate whose
threshold has passed. The ultrafilter may also vary with the requirement. -/
theorem gaps_of_lt_covDfin {ι : Type} (q : ι → FreeUltra) (h : ι → ℕ → ℕ)
    (size : #ι < covDfin) :
    ∃ f : ℕ → ℕ, ∀ i, {k | ∃ j, h i j ≤ k ∧ k < f j} ∈ (q i).val := by
  let D (i : ι) := {f : ℕ → ℕ | ∀ᶠ k in ((q i).val : Filter ℕ), ∀ j, h i j ≤ k → f j ≤ k}
  have non (i) : ¬ FinitelyDominating (D i) := by
    intro dom
    obtain ⟨F,sub,fin,N,cover⟩ := dom (fun j => max (j+1) (h i (j+1)))
    have all : ∀ᶠ k in ((q i).val : Filter ℕ), ∀ f ∈ F, ∀ j, h i j ≤ k → f j ≤ k :=
      fin.eventually_all.mpr fun _ hf => sub hf
    obtain ⟨k,hk,start⟩ :=
      (all.and ((eventually_ge_atTop (h i N)).filter_mono (q i).property)).exists
    have step (j) (hj : N ≤ j) (le : h i j ≤ k) : j+1 ≤ k ∧ h i (j+1) ≤ k := by
      obtain ⟨f,hf,bound⟩ := cover j hj
      exact max_le_iff.mp (bound.trans (hk f hf j le))
    have reach (j) (hj : N ≤ j) : h i j ≤ k := by
      induction j, hj using Nat.le_induction with
      | base => exact start
      | succ j hj ih => exact (step j hj ih).2
    have bad := (step (N+k) (Nat.le_add_right _ _) (reach _ (Nat.le_add_right _ _))).1
    omega
  obtain ⟨f,miss⟩ := avoid_of_lt_covDfin D non size
  refine ⟨f,fun i => ?_⟩
  by_contra fail
  have neg : ∀ᶠ k in ((q i).val : Filter ℕ), ¬ ∃ j, h i j ≤ k ∧ k < f j :=
    Ultrafilter.compl_mem_iff_notMem.mpr fail
  exact miss i (neg.mono fun _ hk j le => le_of_not_gt fun lt => hk ⟨j,le,lt⟩)

end InfinitaryCombinatorics.Invariants

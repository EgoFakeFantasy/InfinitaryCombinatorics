import InfinitaryCombinatorics.PCF.ActualReceivers

/-!
# A single refinement for all original tail laws

Both traces and the threshold map are fixed before choosing any
tail law on the refined club. The level traces come from the
ambient club, not necessarily from its final refinement.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i : Point δ} {C E T : Set (Point δ)} {U : Ideal (Point δ)}
  {B : Cardinal.{u} → Set (Point δ × ℕ)} {d e : ℕ} {D : Set (Point δ)}
  {P : ℕ → Set (Point δ)} {r : ℕ → ℕ}

variable {f : ℕ → ℕ}

structure ReceiverData (k : Point δ → Cardinal.{u}) (μ : Cardinal.{u})
    (C D : Set (Point δ)) (B : Cardinal.{u} → Set (Point δ × ℕ))
    (P : ℕ → Set (Point δ)) (r f : ℕ → ℕ) : Prop where
  ambient : IsClub C
  rows : ∀ n : ℕ, ∀ ρ < μ, OnSupport (fun j => finStep (k j) (n+1)) C ρ →
    ρ ∈ range (fun j => finStep (k j) (n+1))
  club : IsClub D
  sub : D ⊆ C
  limits : ∀ i ∈ D, Order.IsSuccLimit i
  system : JechSystem (rowArray k) B
  levels : TraceTerrace k μ B C P r
  enlarged : ∀ d, d ≤ f d
  tests : ReceiverTests k B P r f D

theorem FiniteRowClub.receiver_data (hf : FiniteRowClub k μ)
    (hm : μ.IsSingular) (hd : δ.IsRegular) (hu : ℵ₀ < δ)
    (hk : ∀ i, δ < k i) (hb : ∀ i, k i < μ)
    (hg : StrictMono k) (hc : ContinuousBelow k)
    (hw : ∀ i, pseudopower (omegaStep (k i)) = Order.succ (omegaStep (k i)))
    {A : Set (Point δ)} (hA : IsClub A) :
    ∃ C ⊆ A, ∃ D B P r f, ReceiverData k μ C D B P r f := by
  letI := Cardinal.noMaxOrder hd.aleph0_le
  letI := point_nonempty hd
  have hco : Order.cof (Point δ) = δ := (Ordinal.cof_toType _).trans hd.cof_ord
  have hcf := hco.trans_ne hu.ne'
  have hω : Cardinal.lift.{u,0} (#ℕ) < Cardinal.lift.{0,u} (Order.cof (Point δ)) := by
    simpa only [mk_nat,lift_aleph0,hco] using
      (Cardinal.lift_lt.mpr hu : Cardinal.lift.{0,u} ℵ₀ < Cardinal.lift.{0,u} δ)
  choose Q hQ hrow using hf
  have hlim := strictLimitPoints_isClub hcf (E := (univ : Set (Point δ)))
    (fun i => ⟨i,trivial,le_rfl⟩)
  let C := A ∩ (StrictLimitPoints univ ∩ ⋂ n, Q n)
  have hC : IsClub C := hA.inter hcf (hlim.inter hcf (IsClub.iInter hcf hω hQ))
  have h0 (j) := (hu.trans (hk j)).le
  have hp (j) := (mk_ord_toType δ).trans_lt (hk j)
  obtain ⟨B,hB⟩ := jech_9_5 (rowArray_regular h0) (rowArray_progressive h0 hp)
  have hs (j) (hj : j ∈ C) :=
    hc.singular hg (isSuccLimit_of_mem_strictLimitPoints_univ hj.2.1) hu (hk j)
  have hr (n : ℕ) (ρ) (ht : ρ < μ)
      (hon : OnSupport (fun j => finStep (k j) (n+1)) C ρ) :=
    hrow n ρ ht (hon.mono (fun _ hj => mem_iInter.mp hj.2.2 n))
  obtain ⟨P,r,h⟩ := traceTerrace_of_club hd hu hk hB hw hC hs hr
  obtain ⟨D,hD,hd',hl,f,hle,ht⟩ := h.receiver_tests hm hd hu hk hb hg hc hw hB hC
  exact ⟨C,inter_subset_left,D,B,P,r,f,hC,hr,hd',hD,hl,hB,h,hle,ht⟩

def LinkedReceivers (k : Point δ → Cardinal.{u}) (D : Set (Point δ))
    (P : ℕ → Set (Point δ)) (r f : ℕ → ℕ)
    (i : Point δ) (U : Ideal (Point δ)) (τ : Cardinal.{u}) : Prop :=
  (horizontalRow k 0 i < τ → ∃ a : ℕ, ∀ d ≥ a, TailJumpSystem k (P (f d)) i (r (f d))) ∧
  (τ < horizontalRow k 0 i → ∀ d, U.Eventually fun j => j ∈ D ∧ j < i ∧ j ∉ P (f d) ∧
    AboveTrace k (P (f d)) j ∧ TailJumpSystem k (P (f d)) j (r (f d)))

theorem ReceiverData.linked (h : ReceiverData k μ C D B P r f)
    (hm : μ.IsSingular) (hu : ℵ₀ < δ) (hk : ∀ j, δ < k j) (hb : ∀ j, k j < μ)
    (hg : StrictMono k) (hc : ContinuousBelow k)
    (hi : i ∈ D) (hU : CutLaw D i U)
    (ht : HasTrueCofinality (frame (horizontalRow k 0) U) (length τ)) :
    LinkedReceivers k D P r f i U τ :=
  ⟨h.tests.same_cut (fun j => (hu.trans (hk j)).le)
    (fun j => (mk_ord_toType δ).trans_lt (hk j)) h.system h.levels h.sub hi hU ht,
    fun hl => h.tests.lower_sites hm hu hk hb hg hc h.system h.levels
      h.enlarged h.limits hi hU ht hl⟩

end InfinitaryCombinatorics.PCF

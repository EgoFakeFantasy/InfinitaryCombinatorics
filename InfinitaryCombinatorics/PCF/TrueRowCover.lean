import InfinitaryCombinatorics.PCF.PureTailSites

/-!
# Finite simultaneous generator tests on an arbitrary stationary trace

Each finite stage receives its own stationary set of inner
cuts. Only clubs of accumulation points of those sets will
be intersected.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i j ε : Point δ} {C E T : Set (Point δ)} {U : Ideal (Point δ)}
  {B : Cardinal.{u} → Set (Point δ × ℕ)} {d m n w : ℕ}
  {S : ℕ → Set (Point δ)} {p q : ℕ → ℕ} {A R D X : Set (Point δ)} {γ : Cardinal.{u}}

def RowAnchor (μ : Cardinal.{u}) (B : Cardinal.{u} → Set (Point δ × ℕ))
    (j : Point δ) (U : Ideal (Point δ)) : Prop :=
  ∀ n : ℕ, ∀ γ < μ, (U.Eventually fun t => (t,n+1) ∈ B γ) → (j,n+1) ∈ B γ

def TrueRowsBelow (k : Point δ → Cardinal.{u})
    (B : Cardinal.{u} → Set (Point δ × ℕ)) (C : Set (Point δ))
    (i j : Point δ) : Prop :=
  j < i ∧ ∀ N : ℕ, ∀ z < i, ∃ t, z < t ∧ t < i ∧ TrueRowsAt k B C t j N

theorem stationary_true_rows (hd : δ.IsRegular) (hu : ℵ₀ < δ) (hk : ∀ j, δ < k j)
    (hB : JechSystem (rowArray k) B) (hC : PcfProject.Stationary C) (N : ℕ) :
    ∃ T : Set (Point δ), PcfProject.Stationary T ∧ ∃ ε, ∀ t ∈ T,
      ∀ j ∈ C, ε < j → j < t → TrueRowsAt k B C t j N := by
  classical
  letI := Cardinal.noMaxOrder hd.aleph0_le
  letI := point_nonempty hd
  have hcf : Order.cof (Point δ) ≠ ℵ₀ := ((Ordinal.cof_toType _).trans hd.cof_ord).trans_ne hu.ne'
  have hstat := isClub_stationary hcf
    (strictLimitPoints_isClub hcf (stationary_isCofinal hC))
  choose! f hf hrows using fun i (hi : i ∈ StrictLimitPoints C) =>
    true_rows_on_tail (C := C) (fun x => (hu.trans (hk x)).le)
      (fun x => (mk_ord_toType δ).trans_lt (hk x)) hB hi.1 N
  obtain ⟨z,S',hs,hs',hz⟩ := exists_stationary_subset_eqOn_const_of_small_initial_segments
    hcf (smallInitialSegments_ord_toType_of_isRegular hd) hstat (f := f) hf
  refine ⟨S',hs',z,fun t ht => ?_⟩
  rw [← show f t = z from hz ht]
  exact hrows t (hs ht)

theorem club_true_rows (hd : δ.IsRegular) (hu : ℵ₀ < δ) (hk : ∀ j, δ < k j)
    (hB : JechSystem (rowArray k) B) (hC : PcfProject.Stationary C) :
    ∃ D : Set (Point δ), IsClub D ∧ ∀ i ∈ D, ∀ j ∈ C ∩ D, j < i →
      TrueRowsBelow k B C i j := by
  letI := Cardinal.noMaxOrder hd.aleph0_le
  letI := point_nonempty hd
  have hco : Order.cof (Point δ) = δ := (Ordinal.cof_toType _).trans hd.cof_ord
  have hcf := hco.trans_ne hu.ne'
  have hω : Cardinal.lift.{u,0} (#ℕ) < Cardinal.lift.{0,u} (Order.cof (Point δ)) := by
    simpa only [mk_nat,lift_aleph0,hco] using
      (Cardinal.lift_lt.mpr hu : Cardinal.lift.{0,u} ℵ₀ < Cardinal.lift.{0,u} δ)
  choose E hE e he using stationary_true_rows hd hu hk hB hC
  choose a ha using fun n => exists_gt (e n)
  let Z n := StrictLimitPoints (E n) ∩ Ici (a n)
  have hz n : IsClub (Z n) := (strictLimitPoints_isClub hcf
    (stationary_isCofinal (hE n))).inter hcf (isClub_Ici _)
  refine ⟨⋂ n, Z n,IsClub.iInter hcf hω hz,fun i hi j hj hji => ⟨hji,?_⟩⟩
  intro N t ht
  obtain ⟨l,hl,hmax,hli⟩ := (mem_iInter.mp hi N).1.2 (max j t) (max_lt hji ht)
  exact ⟨l,(le_max_right _ _).trans_lt hmax,hli,
    he N _ hl _ hj.1 ((ha N).trans_le (mem_iInter.mp hj.2 N).2)
      ((le_max_left _ _).trans_lt hmax)⟩

end InfinitaryCombinatorics.PCF

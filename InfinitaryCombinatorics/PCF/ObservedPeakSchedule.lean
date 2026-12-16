import InfinitaryCombinatorics.PCF.ObservedPeakPalette

/-!
# Fix the whole finite palette on a single observer club
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k b : Point δ → Cardinal.{u}}
  {i j : Point δ} {E Q T S A C D H : Set (Point δ)} {U : Ideal (Point δ)}
  {V : Point δ → Ideal (Point δ)} {G : Cardinal.{u} → Set (Point δ × ℕ)}
  {g : Point δ → Point δ}
  {n m r d : ℕ} {p : ℕ → ℕ} {P : ℕ → Set (Point δ)}
  {x : ℕ → Point δ} {L : Ideal (ULift.{u} ℕ)} {Z : Set ℕ}
  {W : Ideal (Point δ × ℕ)} {y : Point δ × ℕ} {X : Set (Point δ)}
  {z : Point δ → ℕ → Point δ × ℕ}
  {l t : Point δ} {a : ℕ → Point δ} {r' : Point δ × ℕ}
  {I : Type u} {K : Ideal I} {e : I → Point δ} {d' : I → ℕ}
  {R : Set (Point δ × ℕ)}
  {J : Ideal I}
  {Y : Set (Point δ)} {F : Set ℕ} {s : ℕ → ℕ}
theorem ObservedColumn.schedule (h : ObservedColumn k μ G S X d n)
    (hd : δ.IsRegular) (hu : ℵ₀ < δ)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hg : StrictMono k) (hc : ContinuousBelow k) (hx : IsCofinal X) :
    ∃ D, ObservedSchedule k S X D n := by
  letI := Cardinal.noMaxOrder hd.aleph0_le
  letI := point_nonempty hd
  have hco : Order.cof (Point δ) = δ := (Ordinal.cof_toType _).trans hd.cof_ord
  have hcf := hco.trans_ne hu.ne'
  have hω : Cardinal.lift.{u,0} (#ℕ) < Cardinal.lift.{0,u} (Order.cof (Point δ)) := by
    simpa only [mk_nat,lift_aleph0,hco] using
      (Cardinal.lift_lt.mpr hu : Cardinal.lift.{0,u} ℵ₀ < Cardinal.lift.{0,u} δ)
  have aux (m : ℕ) : ∃ D : Set (Point δ), IsClub D ∧
      (m ∈ observedPalette k S X n → ∀ i ∈ S ∩ D, TailRowLevel k X i n m ∧
        ∀ U, CutLaw (S ∩ D) i U → HasTrueCofinality
          (frame (pairedRow k (fun _ => m)) U) (length (finStep (k i) (m+1)))) := by
    by_cases hm : m ∈ observedPalette k S X n
    · obtain ⟨Y,hy,_,hlo,D,hD,hm'⟩ := hm
      refine ⟨D,hD,fun _ i hi => ⟨(hm' _ hi).1.mono hy,fun U hU => ?_⟩⟩
      exact (h.restrict hy).fixed hk hp hg hc hi.1 hlo (hm' _ hi) inter_subset_left
        (fun _ hj => (hm' _ hj).1) hU
    exact ⟨univ,IsClub.univ,fun he => (hm he).elim⟩
  choose D hD hf using aux
  obtain ⟨hfin,hne⟩ := h.palette hd hu hk hp hg hc hx
  have ht (m) : S ∩ (⋂ j, D j) ⊆ S ∩ D m :=
    fun _ hi => ⟨hi.1,mem_iInter.mp hi.2 m⟩
  refine ⟨_,IsClub.iInter hcf hω hD,hfin,hne,?_,
    fun m hm i hi => (hf m hm i (ht m hi)).1,
    fun m hm i hi U hU => (hf m hm i (ht m hi)).2 U (hU.enlarge (ht m))⟩
  rintro m ⟨_,_,_,hl,_⟩
  exact hl

end InfinitaryCombinatorics.PCF

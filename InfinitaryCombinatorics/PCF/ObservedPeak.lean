import InfinitaryCombinatorics.PCF.ObservedColumnBounds

/-!
# Synchronizing the maximum response to one cofinal input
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
/-- Use the original row of height m on the observers but substitute
the actual n-row witnesses on X. No exclusion of points of X outside S. -/
theorem ObservedColumn.substitute (h : ObservedColumn k μ G S X d n)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hg : StrictMono k) (hc : ContinuousBelow k)
    (hi : i ∈ S) (hm : n ≤ m) (ha : A ⊆ S)
    (he : ∀ j ∈ A, TailRowLevel k X j n m) (hU : CutLaw A i U)
    (ht : HasTrueCofinality (frame (pairedRow k (fun _ => m)) U) (length τ)) :
    ∃ r ≥ m, τ = finStep (k i) (r+1) ∧ TailRowLevel k X i n r := by
  obtain ⟨W,hW,hv⟩ := hU.substitute_height hk hp he ht
  obtain ⟨r,hr,hr'⟩ := h.observer.law_height hk hp hg hc hi (h.late.trans_le hm)
    (hU.enlarge ha) ht
  exact ⟨r,hr,hr',W,hW,hr' ▸ hv⟩

theorem ObservedColumn.lift_response (h : ObservedColumn k μ G S X d n)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hg : StrictMono k) (hc : ContinuousBelow k)
    (hi : i ∈ S) (hm : n ≤ m)
    (hl : i ∈ StrictLimitPoints {j ∈ S | TailRowLevel k X j n m}) :
    ∃ r ≥ m, TailRowLevel k X i n r := by
  obtain ⟨U,hU⟩ := prefix_cut_exists hl
  obtain ⟨τ,_,ht⟩ := ultra_tcf_indexed (a := pairedRow k (fun _ => m))
    (fun j => finStep_regular (hk j) m) hU.ultra
  obtain ⟨r,hr,_,hv⟩ := h.substitute hk hp hg hc hi hm (fun _ hj => hj.1)
    (fun _ hj => hj.2) hU ht
  exact ⟨r,hr,hv⟩

/-- The maximum response m is seen at every observing station on
one club, and is attained using precisely the specified input X. -/
def ObservedPeak (k : Point δ → Cardinal.{u}) (S X : Set (Point δ)) (n m : ℕ) :=
  n ≤ m ∧ ∃ D : Set (Point δ), IsClub D ∧ ∀ i ∈ S ∩ D, RowPeak k X i n m

theorem ObservedColumn.peak (h : ObservedColumn k μ G S X d n)
    (hd : δ.IsRegular) (hu : ℵ₀ < δ)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hg : StrictMono k) (hc : ContinuousBelow k) (hx : IsCofinal X) :
    ∃ m, ObservedPeak k S X n m := by
  letI := Cardinal.noMaxOrder hd.aleph0_le
  letI := point_nonempty hd
  have hcf : Order.cof (Point δ) ≠ ℵ₀ :=
    ((Ordinal.cof_toType _).trans hd.cof_ord).trans_ne hu.ne'
  let Z (r) := {j ∈ S | TailRowLevel k X j n r}
  obtain ⟨D,hD,_,ha⟩ := recurrent_height_club hd hu h.observer.plateau.stationary Z
  let R := {r | n ≤ r ∧ (Z r ∩ D).Nonempty}
  obtain ⟨i,hi,hi',hil⟩ := stationary_meets_club h.observer.plateau.stationary
    (hD.inter hcf (strictLimitPoints_isClub hcf hx))
  obtain ⟨l,hl,hl'⟩ := h.exists_height hk hp hg hc hi hil
  have hr : R.Nonempty := ⟨l,hl,i,⟨hi,hl'⟩,hi'⟩
  obtain ⟨t,ht⟩ := h.ceiling hk hp hi hl'
  have hfin : R.Finite := by
    refine (finite_Iic t).subset ?_
    intro r hr'
    obtain ⟨q,hq,hq'⟩ := h.lift_response hk hp hg hc hi hr'.1 (ha r hr'.2 hi')
    exact hq.trans (ht q hq')
  obtain ⟨m,hm,hmax⟩ := Set.exists_max_image R id hfin hr
  refine ⟨m,hm.1,D,hD,?_⟩
  rintro j ⟨hj,hj'⟩
  have hle (r) (hr' : n ≤ r) (he : TailRowLevel k X j n r) : r ≤ m :=
    hmax r ⟨hr',j,⟨hj,he⟩,hj'⟩
  obtain ⟨r,hmr,he⟩ := h.lift_response hk hp hg hc hj hm.1 (ha m hm.2 hj')
  exact ⟨le_antisymm (hle _ (hm.1.trans hmr) he) hmr ▸ he,hle⟩

end InfinitaryCombinatorics.PCF

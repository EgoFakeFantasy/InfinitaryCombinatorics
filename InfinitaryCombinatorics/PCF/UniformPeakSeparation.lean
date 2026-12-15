import InfinitaryCombinatorics.PCF.PeakTailGuard

/-!
# One tail for all finite cross-height exclusions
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
/-- High inputs are from the full ambient C. Only the upper caps
are required to be the nested pure ones. No order assumption on
the two station indices is made. -/
def PeakSeparation (k : Point δ → Cardinal.{u}) (G : Cardinal.{u} → Set (Point δ × ℕ))
    (C H : Set (Point δ)) (p : ℕ → ℕ) (t : Point δ) : Prop :=
  ∀ j ∈ C, t < j → ∀ l ∈ H, ∀ n m, p n < m →
    (j,m+1) ∉ G (finStep (k l) (p n+1))

theorem PeakGeneratorGrid.separate (h : PeakGeneratorGrid k μ G H p)
    (hm : μ.IsSingular) (hd : δ.IsRegular) (hu : ℵ₀ < δ)
    (hk : ∀ j, δ < k j) (hb : ∀ j, k j < μ)
    (hg : StrictMono k) (hc : ContinuousBelow k)
    (hr : ∀ m, ∀ ν < μ, OnSupport (pairedRow k (fun _ => m)) C ν →
      ν ∈ range (pairedRow k (fun _ => m))) :
    ∃ t, PeakSeparation k G C H p t := by
  classical
  letI := point_nonempty hd
  have hω : #(ULift.{u} ℕ) < δ := by simpa only [mk_uLift,mk_nat,lift_aleph0] using hu
  choose! a ha using fun n m (hn : p n < m) =>
    not_isCofinal_iff.mp (h.no_cofinal_cross hm hd hu hk hb hg hc (hr m) hn)
  choose s hs using fun n => strict_bound hd hω (fun m => a n m.down)
  obtain ⟨t,ht⟩ := strict_bound hd hω (fun n => s n.down)
  refine ⟨t,fun j hj htj l hl n m hn he => ?_⟩
  have hl' : j < a n m := ha n m hn j ⟨hj,l,hl,he⟩
  exact htj.not_ge ((hl'.trans (hs n ⟨m⟩)).trans (ht ⟨n⟩)).le

end InfinitaryCombinatorics.PCF

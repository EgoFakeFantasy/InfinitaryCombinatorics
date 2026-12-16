import InfinitaryCombinatorics.PCF.ObserverCellCeiling

/-!
# Read out the maximum of the individual cell at every closed cut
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
  {L' M : Set (Point δ)} {w : ℕ → Cardinal.{u}}
  {q r₀ : ℕ} {B B' : Set (Point δ)}
/-- A maximum on a complete cell prefix, with cofinal attainment. -/
structure CellMaximum (k : Point δ → Cardinal.{u}) (X : Set (Point δ))
    (n : ℕ) (i : Point δ) (ν : Cardinal.{u}) : Prop where
  tail : ∃ W, CutLaw X i W ∧
    HasTrueCofinality (frame (pairedRow k (fun _ => n)) W) (length ν)
  maximum : ∀ ξ, OnSupport (pairedRow k (fun _ => n)) (X ∩ Iio i) ξ → ξ ≤ ν

theorem ObserverAtlas.cell_maximum (h : ObserverAtlas k μ G E S H d)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hn : d < n) (hm : m ∈ observedHeights k G E S n)
    (hi : i ∈ H) (hg : GatesBelow k G H i) :
    CellMaximum k (observerCell k G E S H n m) n i (finStep (k i) (m+1)) := by
  refine ⟨h.colour_at hk hp hn hm hi hg,?_⟩
  rintro ξ ⟨J,hJ,hns,ht⟩
  have he : J.Eventually (observerCell k G E S H n m ∩ Iio i : Set (Point δ)) :=
    (hJ.small_or_compl_small _).resolve_left hns
  exact pairedRow_le_of_generator hk hp h.observer.system hJ ht
    (J.eventually_mono he fun _ hj => h.at_gate hn hm hi hg hj.1.2.1 hj.2)

theorem ObserverAtlas.cell_cofinal (h : ObserverAtlas k μ G E S H d)
    (hd : δ.IsRegular) (hu : ℵ₀ < δ)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hn : d < n) (hm : m ∈ observedHeights k G E S n) :
    IsCofinal (observerCell k G E S H n m) := by
  letI := Cardinal.noMaxOrder hd.aleph0_le
  letI := point_nonempty hd
  have hcf := cof_ord_toType_ne_aleph0_of_isRegular_of_aleph0_lt hd hu
  obtain ⟨M,hM,hg⟩ := gatesBelow_club k G H hd hu
  intro j
  obtain ⟨l,hjl⟩ := exists_gt j
  obtain ⟨i,⟨hi,hiM⟩,hli⟩ := stationary_isCofinal (stationary_inter_isClub hcf h.stationary hM) l
  obtain ⟨U,hU,_⟩ := h.colour_at hk hp hn hm hi (hg i hiM)
  by_contra hneg
  exact hU.ultra.1.not_eventually_of_forall_not
    (fun a ha => hneg ⟨a,ha.1.1,ha.2.le⟩) (U.eventually_and hU.sites (hU.finalSeg j (hjl.trans_le hli)))

end InfinitaryCombinatorics.PCF

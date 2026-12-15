import InfinitaryCombinatorics.PCF.StationaryRowBound

/-!
# The peak height is attained throughout one stationary trace
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k b : Point δ → Cardinal.{u}}
  {i j : Point δ} {E Q T S A C D H : Set (Point δ)} {U : Ideal (Point δ)}
  {V : Point δ → Ideal (Point δ)} {G : Cardinal.{u} → Set (Point δ × ℕ)}
  {g : Point δ → Point δ}
  {n m r d : ℕ} {p : ℕ → ℕ} {P : ℕ → Set (Point δ)}
/-- m is the actual maximum of the realized tail heights, not an
externally imposed height bound. -/
def RowPeak (k : Point δ → Cardinal.{u}) (S : Set (Point δ))
    (i : Point δ) (n m : ℕ) : Prop :=
  TailRowLevel k S i n m ∧ ∀ r ≥ n, TailRowLevel k S i n r → r ≤ m

theorem SelfRowCap.lift_height (h : SelfRowCap k μ G S d)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hg : StrictMono k) (hc : ContinuousBelow k)
    (hi : i ∈ S) (hn : d < n) (hm : n ≤ m)
    (hl : i ∈ StrictLimitPoints {j ∈ S | TailRowLevel k S j n m}) :
    ∃ r ≥ m, TailRowLevel k S i n r := by
  obtain ⟨U,hU⟩ := prefix_cut_exists hl
  obtain ⟨τ,_,ht⟩ := ultra_tcf_indexed (a := pairedRow k (fun _ => m))
    (fun j => finStep_regular (hk j) m) hU.ultra
  obtain ⟨r,hr,_,hv⟩ := h.propagate hk hp hg hc hi hn hm (fun _ hj => hj.1)
    (fun _ hj => hj.2) hU ht
  exact ⟨r,hr,hv⟩

theorem SelfRowCap.peak (h : SelfRowCap k μ G S d)
    (hd : δ.IsRegular) (hu : ℵ₀ < δ)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hg : StrictMono k) (hc : ContinuousBelow k) (hn : d < n) :
    ∃ m ≥ n, ∃ D : Set (Point δ), IsClub D ∧ ∀ i ∈ S ∩ D, RowPeak k S i n m := by
  let Z (r) := {j ∈ S | TailRowLevel k S j n r}
  obtain ⟨D,hD,hl,ha⟩ := recurrent_height_club hd hu h.plateau.stationary Z
  let R := {r | n ≤ r ∧ (Z r ∩ D).Nonempty}
  obtain ⟨i,hi,hi'⟩ := stationary_meets_club h.plateau.stationary hD
  obtain ⟨l,hl',hl''⟩ := h.exists_height hk hp hg hc hi (hl hi') hn
  have hr : R.Nonempty := ⟨l,hl',i,⟨hi,hl''⟩,hi'⟩
  obtain ⟨t,ht⟩ := h.height_ceiling hk hp hg hc hi (hl hi') hn
  have hfin : R.Finite := by
    refine (finite_Iic t).subset ?_
    intro r hr'
    obtain ⟨p,hp',hp''⟩ := h.lift_height hk hp hg hc hi hn hr'.1 (ha r hr'.2 hi')
    exact hp'.trans (ht p hp'')
  obtain ⟨m,hm,hmax⟩ := Set.exists_max_image R id hfin hr
  refine ⟨m,hm.1,D,hD,?_⟩
  rintro j ⟨hj,hj'⟩
  have hle (r) (hr' : n ≤ r) (he : TailRowLevel k S j n r) : r ≤ m :=
    hmax r ⟨hr',j,⟨hj,he⟩,hj'⟩
  obtain ⟨r,hmr,he⟩ := h.lift_height hk hp hg hc hj hn hm.1 (ha m hm.2 hj')
  exact ⟨le_antisymm (hle _ (hm.1.trans hmr) he) hmr ▸ he,hle⟩

end InfinitaryCombinatorics.PCF

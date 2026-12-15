import InfinitaryCombinatorics.PCF.WindowLast

/-!
# The exact slab threshold and uniqueness of the support

A true scale of the specified length on another cutoff forces that
cutoff to lie strictly above the common last miss, modulo the
bounded ideal. Conversely that inequality is sufficient.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν θ χ ξ : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i : Point δ} {C X : Set (Point δ)} {K U V : Ideal (Point δ)}
  {B : Cardinal.{u} → Set (Point δ × ℕ)} {g : Point δ → ℕ}

theorem UniformEdgeAt.slab_iff (h : UniformEdgeAt k X i g τ)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hτ : τ.IsRegular) {hi : ∃ j, j < i} (d : Point δ → ℕ) :
    HasTrueCofinality (frame (rowArray k)
      (heightSlab (cutWindow X i hi) (fun j n => (j,n+1)) d)) (length τ) ↔
      (cutWindow X i hi).Eventually fun j => g j < d j := by
  obtain ⟨hst,_,_,ht,hf⟩ := h
  let K := cutWindow X i hi
  let r (j : Point δ) (n : ℕ) := (j,n+1)
  have hpos : K.IsProper := strict_cut_proper hst.2.1
  have hr := rowArray_regular hk
  constructor
  · intro hd
    apply heightSlab.descend
    intro V hv hl
    by_contra hn
    have he : V.Eventually fun j => d j ≤ g j :=
      V.eventually_mono ((hv.eventually_or_eventually_not _).resolve_left hn)
        fun _ hj => le_of_not_gt hj
    obtain ⟨ν,_,hne,hν⟩ := (hf V hv hl).1
    obtain ⟨s⟩ := strict_scale_of_tcf hr hd hτ
    have hle := heightSlab.graph (r := r) hl he
    have hc := tcf_of_scale _ hτ ((s.withLargerIdeal _ hle).toScale
      (hv.pushforward (fun j => r j (g j))).1)
    exact hne (unique_tcf _ ((raw_height_iff hk hp hv _ _).mpr hν) hc)
  intro he
  obtain ⟨s⟩ := strict_scale_of_tcf hr ht hτ
  have hle : (heightSlab K r (fun j => g j + 1)).Le (heightSlab K r d) :=
    heightSlab.mono he
  exact tcf_of_scale _ hτ ((s.withLargerIdeal _ hle).toScale (heightSlab.proper hpos))

theorem MaximalEdgeAt.support_le {Y : Set (Point δ)} {f : Point δ → ℕ}
    (h : MaximalEdgeAt k C X i g τ) (h' : MaximalEdgeAt k C Y i f τ)
    {hi : ∃ j, j < i} :
    (cutWindow X i hi).Eventually Y := by
  apply heightSlab.descend
  intro V hv hl
  obtain ⟨hz,hx⟩ := cutWindow.law hv hl h.1
  exact (h'.2.2 V hz).mpr ((h.2.2 V hz).mp hx)

theorem MaximalEdgeAt.edge_le {Y : Set (Point δ)} {f : Point δ → ℕ}
    (h : MaximalEdgeAt k C X i g τ) (h' : MaximalEdgeAt k C Y i f τ)
    {hi : ∃ j, j < i} :
    (cutWindow X i hi).Eventually fun j => g j ≤ f j := by
  apply heightSlab.descend
  intro V hv hl
  obtain ⟨hz,hx⟩ := cutWindow.law hv hl h.1
  have hy := (h'.2.2 V hz).mpr ((h.2.2 V hz).mp hx)
  have hle : (cutWindow Y i hi).Le V := by
    rintro S ⟨t,ht,hs⟩
    exact V.subset_small (V.eventually_and hy (hz.finalSeg t ht))
      fun j hj h' => hs j h'.1 h'.2 hj
  obtain ⟨_,_,_,_,hX⟩ := h.2.1
  obtain ⟨_,_,_,_,hY⟩ := h'.2.1
  obtain ⟨ν,_,hne,ht⟩ := (hX V hv hl).1
  exact (hv.eventually_or_eventually_not (fun j => g j ≤ f j)).resolve_right
    fun he => hne (unique_tcf _ ht ((hY V hv hle).2 g
      (V.eventually_mono he fun _ hj => lt_of_not_ge hj)))

end InfinitaryCombinatorics.PCF

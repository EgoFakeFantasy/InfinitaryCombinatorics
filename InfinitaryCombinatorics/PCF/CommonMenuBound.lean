import InfinitaryCombinatorics.PCF.CommonMenuSum

/-!
# Any unbounded intersection below the summit already contains a shared on-carrier reading
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {C E D T S : Set (Point δ)}
  {U V J : Ideal (Point δ)} {P : Point δ → Set (Ideal (Point δ))}
  {i j : Point δ} {d a b n : ℕ} {hd : δ.IsRegular} {hu : ℵ₀ < δ}
  {K : Ideal (CutFiber P)} {x : CutFiber P}
  {L : Type u} {c : Point δ → L} {R : Set (Point δ) → Set (Point δ)}
  {V₁ V₂ : Point δ → Ideal (Point δ)} {p q : Point δ → Cardinal.{u}}
  {H F : Set (Point δ)} {A : Point δ → Cardinal.{u}}
theorem NestedTrace.common_cofinal (w : NestedTrace k μ G E d)
    (h : CutRowData k μ G C) (hd : δ.IsRegular)
    (he : ∀ ξ < μ, ∃ i, ξ < k i) (hs : S ⊆ E) (ha : d ≤ a)
    (hc : ∀ j, ∃ ν < μ, k j < ν ∧
      OnSupport (rowArray k) (columnMenu S a) ν ∧ OnSupport (rowArray k) (columnMenu T b) ν) :
    ∃ τ ∈ range (rowArray k), OnSupport (rowArray k) (columnMenu S a) τ ∧
      OnSupport (rowArray k) (columnMenu T b) τ := by
  classical
  letI := point_nonempty hd
  letI := Cardinal.noMaxOrder hd.aleph0_le
  choose A hA hA' hp hq using hc
  choose t ht using fun j => he _ (hA j)
  obtain ⟨F,hF,hf⟩ := club_closed_below hd h.uncountable t
  have hco := cof_ord_toType_ne_aleph0_of_isRegular_of_aleph0_lt hd h.uncountable
  obtain ⟨i,hi,hcl,hl⟩ := w.stationary _
    (hF.inter hco (strictLimitPoints_isClub hco (stationary_isCofinal w.stationary)))
  obtain ⟨U,u⟩ := prefix_cut_exists hl
  have hr (j) := h.support_regular (hp j)
  obtain ⟨τ,hτ,ht'⟩ := ultra_tcf_indexed hr u.ultra
  have hv : U.Eventually (fun j => A j < k i) :=
    U.eventually_mono u.sites fun j hj => (ht j).trans (h.strict (hf i hcl j hj.2))
  have hs' := h.menu_sum u.ultra hp ht' hv
  have ht'' := h.menu_sum u.ultra hq ht' hv
  have hi' := isSuccLimit_of_mem_strictLimitPoints_univ (strictLimitPoints_mono (subset_univ _) hl)
  have hlo := u.lower h.continuous h.strict hi' (w.singular i hi) hr hA' ht'
  have hhi := w.whole_upper h hi (fun _ hj => ⟨hs hj.1,hj.2⟩) ha hs'
  exact ⟨τ,h.block_carrier hτ hlo hhi,hs'.mono (fun _ hx => ⟨hx.1.1,hx.2⟩),
    ht''.mono (fun _ hx => ⟨hx.1.1,hx.2⟩)⟩

theorem MissesColumn.common_bound (v : MissesColumn k G S T a)
    (h : CutRowData k μ G C) (hd : δ.IsRegular) (he : ∀ ξ < μ, ∃ i, ξ < k i)
    (w : NestedTrace k μ G E d) (r : NestedTrace k μ G T b) (hs : S ⊆ E) (ha : d ≤ a) :
    ∃ l, ∀ τ < μ, OnSupport (rowArray k) (columnMenu S a) τ →
      OnSupport (rowArray k) (columnMenu T b) τ → τ ≤ k l := by
  by_contra! hn
  obtain ⟨_,hc,hu,hv⟩ := w.common_cofinal h hd he hs ha
    (fun j => by
      obtain ⟨ν,hν,hp,hq,hl⟩ := hn j
      exact ⟨ν,hν,hl,hp,hq⟩)
  exact v.carrier_disjoint h hd he r hu hc hv

end InfinitaryCombinatorics.PCF

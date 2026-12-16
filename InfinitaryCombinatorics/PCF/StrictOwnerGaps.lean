import InfinitaryCombinatorics.PCF.SplitOwnerExtension

/-!
# Disjoint forward gaps selected before any owner law
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {C S E : Set (Point δ)} {J U : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {d : ℕ}
  {V : Point δ → Ideal (Point δ)} {q y : Point δ → Point δ}
  {r : Point δ → ℕ} {i j : Point δ}

/-- Owners are stationary. Their open right gaps are disjoint.
The inner laws live in those gaps and reflect all positive heights
back to the corresponding left endpoint. -/
structure OrderedGap (k : Point δ → Cardinal.{u}) (μ : Cardinal.{u})
    (G : Cardinal.{u} → Set (Point δ × ℕ)) (C E : Set (Point δ)) (d : ℕ)
    (y q : Point δ → Point δ) (V : Point δ → Ideal (Point δ)) : Prop where
  trace : TracePlateau k μ G C d
  owners : E ⊆ C
  stationary : PcfProject.Stationary E
  next : ∀ j, y j ∈ E ∧ j < y j ∧ ∀ t ∈ E, j < t → y j ≤ t
  cells : ∀ j ∈ E, ∀ l, j < l → l < y j → q l = j ∧ l ∉ E
  ultra : ∀ j, (V j).IsUltrafilterDual
  active : ∀ j ∈ E, CutLaw C (y j) (V j) ∧ RowAnchor μ G j (V j)

theorem strict_owner_gaps (hd : δ.IsRegular) (hs : PcfProject.Stationary E) :
    ∃ y q : Point δ → Point δ,
      (∀ j, y j ∈ E ∧ j < y j ∧ ∀ t ∈ E, j < t → y j ≤ t) ∧
      ∀ j ∈ E, ∀ l, j < l → l < y j → q l = j ∧ l ∉ E := by
  classical
  letI := Cardinal.noMaxOrder hd.aleph0_le
  have hn (j : Point δ) : ∃ t ∈ E, j < t ∧ ∀ u ∈ E, j < u → t ≤ u := by
    obtain ⟨l,hl⟩ := exists_gt j
    obtain ⟨u,hu,hle⟩ := stationary_isCofinal hs l
    obtain ⟨t,ht,hmin⟩ := wellFounded_lt.has_min {x ∈ E | j < x}
      ⟨u,hu,hl.trans_le hle⟩
    exact ⟨t,ht.1,ht.2,fun x hx hjx => le_of_not_gt (hmin x ⟨hx,hjx⟩)⟩
  choose y hy hy' hmin using hn
  let P (l j : Point δ) := j ∈ E ∧ j < l ∧ l < y j
  let q (l : Point δ) := if h : ∃ j, P l j then h.choose else l
  refine ⟨y,q,fun j => ⟨hy j,hy' j,hmin j⟩,?_⟩
  intro j hj l hjl hly
  refine ⟨?_,fun hl => hly.not_ge (hmin j l hl hjl)⟩
  have h : ∃ j, P l j := ⟨j,hj,hjl,hly⟩
  unfold q
  rw [dif_pos h]
  obtain ⟨he,hl,hu⟩ := h.choose_spec
  exact le_antisymm
    (le_of_not_gt fun hj' => hly.not_ge ((hmin j _ he hj').trans hl.le))
    (le_of_not_gt fun hj' => hu.not_ge ((hmin _ _ hj hj').trans hjl.le))

end InfinitaryCombinatorics.PCF

import InfinitaryCombinatorics.PCF.ColumnUniformSource

/-!
# Moving from a true fixed-row support to the actual terminal-and-late-height menu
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
theorem CutRowData.menu_row (h : CutRowData k μ G C)
    (hn : a ≤ n) (ht : OnSupport (horizontalRow k (n+1)) S τ) :
    OnSupport (rowArray k) (columnMenu S a) τ := by
  obtain ⟨U,hu,hs,ht'⟩ := ht
  let m := fun j : Point δ => (j,n+1)
  have hp (x) : #(Point δ) < rowArray k x :=
    (h.size x.1).trans (base_lt_horizontalRow k x.2 x.1)
  refine ⟨U.pushforward m,hu.pushforward m,?_,
    (readout_tcf_iff m (rowArray_regular h.aleph) hp hu τ).mpr ht'⟩
  intro hn'
  exact ((hu.pushforward m).small_iff_not_eventually _).mp hn'
    (show U.Eventually (fun j => m j ∈ columnMenu S a) from
      U.eventually_mono ((hu.small_or_compl_small _).resolve_left hs)
        (fun _ hj => ⟨hj,Or.inr (Nat.lt_succ_of_le hn)⟩))

theorem CutRowData.menu_terminal (h : CutRowData k μ G C)
    (ht : OnSupport (horizontalRow k 0) S τ) (a : ℕ) :
    OnSupport (rowArray k) (columnMenu S a) τ := by
  obtain ⟨U,hu,hs,ht'⟩ := ht
  exact terminal_tcf_support h.aleph h.size hu ht'
    (U.eventually_mono ((hu.small_or_compl_small _).resolve_left hs)
      (fun _ hj => ⟨hj,Or.inl rfl⟩))

theorem CutRowData.support_regular (h : CutRowData k μ G C)
    {A : Set (Point δ × ℕ)} (ht : OnSupport (rowArray k) A τ) : τ.IsRegular := by
  obtain ⟨_,hu,_,ht'⟩ := ht
  exact true_length_regular (rowArray_regular h.aleph) hu.1 ht'

end InfinitaryCombinatorics.PCF

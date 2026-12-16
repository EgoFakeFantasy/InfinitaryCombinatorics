import InfinitaryCombinatorics.PCF.ColumnMenuSpectrum

/-!
# Every mixed spectrum, including the terminal slot, omits one closed block at every target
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
theorem MissesColumn.mixed_hole (v : MissesColumn k G S T a)
    (h : CutRowData k μ G C) (r : NestedTrace k μ G T b)
    (hi : i ∈ T) (ht : OnSupport (rowArray k) (columnMenu S a) τ) :
    τ ∉ Icc (finStep (k i) (b+1)) (horizontalRow k 0 i) := by
  rintro ⟨hl,hu⟩
  rcases hu.eq_or_lt with he|hl'
  · exact v.spectral h hi ht ((h.system.generates _).fiber (rowArray_regular h.aleph)
      (rowArray_progressive h.aleph h.size) (i := (i,0)) rfl) he.symm
  have hb : τ < omegaStep (k i) := lt_of_le_of_ne (Order.lt_succ_iff.mp hl')
    (fun he => (omegaStep_singular (h.aleph i)).not_isRegular (he ▸ h.support_regular ht))
  obtain ⟨m,hm⟩ := below_omegaStep hb
  obtain ⟨s,hs⟩ := mem_finStep_interval ((lt_finStep_succ _ b).trans_le hl) hm.le
  have hbs := Nat.le_of_succ_le_succ ((finStep_strictMono _).le_iff_le.mp (hl.trans_eq hs))
  exact v.spectral h hi ht (r.tail i hi s.val hbs) hs.symm

theorem MissesColumn.pure_hole (v : MissesColumn k G S T a)
    (h : CutRowData k μ G C) (hd : δ.IsRegular)
    (w : NestedTrace k μ G E d) (r : NestedTrace k μ G T b)
    (hs : S ⊆ E) (hi : i ∈ T) (hn : a ≤ n) (hb : b ≤ n)
    (ht : OnSupport (horizontalRow k (n+1)) S τ) :
    τ ∉ Ico (k i) (finStep (omegaStep (k i)) (n+1)) := by
  rintro ⟨hl,hu⟩
  have hw := h.menu_row hn ht
  have hlt : k i < τ := lt_of_le_of_ne hl (fun he =>
    (r.singular _ hi).not_isRegular (he.symm ▸ h.support_regular hw))
  have ho : omegaStep (k i) < μ :=
    (Order.lt_succ _).trans (r.toTracePlateau.small_entry h hd (i,0))
  obtain ⟨m,hm,he⟩ := finite_level_of_row (r.singular _ hi) hlt hu
    (w.rows n τ (hu.trans (finStep_lt ho h.singular _)) (ht.mono hs))
  exact v.spectral h hi hw (r.tail _ hi m (hb.trans hm)) he.symm

end InfinitaryCombinatorics.PCF

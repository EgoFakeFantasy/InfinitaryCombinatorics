import InfinitaryCombinatorics.PCF.TerminalColumnCap

/-!
# One initial point outside every opposite terminal forces all subsequent points outside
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
theorem TerminalColumnPair.omitted (z : TerminalColumnPair k μ G E T D d b p q)
    (h : CutRowData k μ G C) (hd : δ.IsRegular) :
    ∃ l ∈ E, ∀ i ∈ T, (l,0) ∉ G (horizontalRow k 0 i) := by
  classical
  letI := point_nonempty hd
  letI := Cardinal.noMaxOrder hd.aleph0_le
  have hco := cof_ord_toType_ne_aleph0_of_isRegular_of_aleph0_lt hd h.uncountable
  by_contra! hn
  have aux (j : Point δ) : ∃ t, j ∈ E → t ∈ T ∧ (j,0) ∈ G (horizontalRow k 0 t) := by
    by_cases hj : j ∈ E
    · obtain ⟨t,ht,hh⟩ := hn j hj
      exact ⟨t,fun _ => ⟨ht,hh⟩⟩
    exact ⟨j,fun hh => (hj hh).elim⟩
  choose t ht using aux
  obtain ⟨F,hF,hf⟩ := club_closed_below hd h.uncountable t
  obtain ⟨i,hi,hD,hiF⟩ := z.right.stationary _ (z.club.inter hco hF)
  obtain ⟨W,x⟩ := z.left_read
  have u := x.active i (z.limits hD).1
  have he := terminal_le_of_mem h.aleph h.size h.system u.ultra (x.reads i)
    ((W i).eventually_mono u.sites fun j hj =>
      h.system.transitive _ _ (z.right.nested i hi (t j) (ht _ hj.1).1 (hf i hiF j hj.2))
        (ht _ hj.1).2)
  exact (z.exact h ⟨hi,hD⟩).2.1.not_ge (he.trans (Order.succ_le_of_lt (lt_omegaStep _)))

theorem TerminalColumnPair.omitted_tail (z : TerminalColumnPair k μ G E T D d b p q)
    (h : CutRowData k μ G C) (hd : δ.IsRegular) :
    ∃ l, ∀ j ∈ E, l < j → ∀ i ∈ T, (j,0) ∉ G (horizontalRow k 0 i) := by
  obtain ⟨l,hl,ho⟩ := z.omitted h hd
  exact ⟨l,fun j hj hlj i hi hv =>
    ho i hi (h.system.transitive _ _ hv (z.left.nested j hj l hl hlj))⟩

end InfinitaryCombinatorics.PCF

import InfinitaryCombinatorics.PCF.ColumnPairBounded

/-!
# A whole mixed prefix is bounded by every later terminal of its own chain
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
def columnMenu (E : Set (Point δ)) (d : ℕ) : Set (Point δ × ℕ) :=
  {x | x.1 ∈ E ∧ (x.2 = 0 ∨ d < x.2)}

theorem NestedTrace.whole_cap (w : NestedTrace k μ G E d)
    (h : CutRowData k μ G C) (hi : i ∈ E) (hs : S ⊆ E ∩ Iio i) (ha : d ≤ a) :
    columnMenu S a ⊆ G (horizontalRow k 0 i) := by
  rintro ⟨j,_|n⟩ ⟨hj,hl⟩
  · exact w.nested _ hi _ (hs hj).1 (hs hj).2
  exact h.system.transitive _ _ (w.nested _ hi _ (hs hj).1 (hs hj).2)
    (w.tail _ (hs hj).1 n (ha.trans (Nat.le_of_lt_succ (hl.resolve_left (Nat.succ_ne_zero n)))))

theorem NestedTrace.whole_upper (w : NestedTrace k μ G E d)
    (h : CutRowData k μ G C) (hi : i ∈ E) (hs : S ⊆ E ∩ Iio i) (ha : d ≤ a)
    (hv : OnSupport (rowArray k) (columnMenu S a) ν) : ν ≤ horizontalRow k 0 i :=
  Order.lt_succ_iff.mp ((below_iff_onSupport (rowArray_regular h.aleph)).mp
    (h.system.generates _).small _ (hv.mono (w.whole_cap h hi hs ha)))

theorem TraceColumn.below (z : TraceColumn k E V₁ p)
    (w : NestedTrace k μ G E d) (h : CutRowData k μ G C) (hd : δ.IsRegular)
    (hi : i ∈ StrictLimitPoints E) : p i < μ := by
  letI := Cardinal.noMaxOrder hd.aleph0_le
  obtain ⟨s,his⟩ := exists_gt i
  obtain ⟨t,ht,hst⟩ := stationary_isCofinal w.stationary s
  have u := z.active i hi
  have ha := terminal_le_of_mem h.aleph h.size h.system u.ultra (z.reads i)
    ((V₁ i).eventually_mono u.sites fun j hj =>
      w.nested t ht j hj.1 ((show j < i from hj.2).trans (his.trans_le hst)))
  exact ha.trans_lt (w.toTracePlateau.small_entry h hd (t,0))

end InfinitaryCombinatorics.PCF

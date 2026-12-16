import InfinitaryCombinatorics.PCF.NestedTraceIterate

/-!
# At a common accumulation cut equality is inherited from an unbounded set of equalities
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
theorem TraceColumn.equal_at (z : TraceColumn k E V₁ p)
    (w : NestedTrace k μ G E d) (h : CutRowData k μ G C)
    (y : TraceColumn k T V₂ q) (r : NestedTrace k μ G T b)
    (hi : i ∈ StrictLimitPoints
      {j ∈ StrictLimitPoints E ∩ StrictLimitPoints T | p j = q j}) : p i = q i := by
  obtain ⟨U,u⟩ := prefix_cut_exists hi
  have he := z.iterate w h (u.enlarge (fun _ hj => hj.1.1))
  have ht := y.iterate r h (u.enlarge (fun _ hj => hj.1.2))
  have eq := tcf_of_eventual_eq z.regular y.regular u.ultra.1 (z.regular i)
    (U.eventually_mono u.sites fun _ hj => hj.1.2) he
  exact unique_tcf _ eq ht

theorem TraceColumn.high (z : TraceColumn k E V₁ p)
    (w : NestedTrace k μ G E d) (h : CutRowData k μ G C)
    (hi : i ∈ lateFront k E) : omegaStep (omegaStep (k i)) < p i := by
  obtain ⟨U,a,u,_,τ,ht,hh,_⟩ := lateFront.mem_iff.mp hi
  exact hh.trans_eq (unique_tcf _ ht (z.read w h u))

theorem TraceColumn.separated (z : TraceColumn k E V₁ p)
    (w : NestedTrace k μ G E d) (h : CutRowData k μ G C)
    (y : TraceColumn k T V₂ q) (r : NestedTrace k μ G T b)
    (hd : δ.IsRegular) (ht : T ⊆ lateFront k E) :
    ∃ l, ∀ i ≥ l, i ∈ StrictLimitPoints E → i ∈ StrictLimitPoints T → p i ≠ q i := by
  letI := point_nonempty hd
  letI := Cardinal.noMaxOrder hd.aleph0_le
  have hco := cof_ord_toType_ne_aleph0_of_isRegular_of_aleph0_lt hd h.uncountable
  by_contra! hn
  have hcf : IsCofinal {j ∈ StrictLimitPoints E ∩ StrictLimitPoints T | p j = q j} := by
    intro l
    obtain ⟨i,hi,he,ht',h'⟩ := hn l
    exact ⟨i,⟨⟨he,ht'⟩,h'⟩,hi⟩
  obtain ⟨i,hi,hl⟩ := r.stationary _ (strictLimitPoints_isClub hco hcf)
  have hT : i ∈ StrictLimitPoints T := by
    refine ⟨hl.1,fun l hli => ?_⟩
    obtain ⟨j,hj,h1,h2⟩ := hl.2 _ hli
    obtain ⟨s,hs,h3,h4⟩ := hj.1.2.2 _ h1
    exact ⟨s,hs,h3,h4.trans h2⟩
  have e := (z.equal_at w h y r hl).trans (y.own r h hi hT)
  have hle : p i ≤ omegaStep (omegaStep (k i)) :=
    e.trans_le (Order.succ_le_of_lt (lt_omegaStep _))
  exact (z.high w h (ht hi)).not_ge hle

end InfinitaryCombinatorics.PCF

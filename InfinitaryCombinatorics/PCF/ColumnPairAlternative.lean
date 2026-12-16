import InfinitaryCombinatorics.PCF.TerminalColumnPair

/-!
# The nested-column alternative can start inside a prescribed stationary set of countable cuts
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
theorem FiniteRowClub.front_any (hf : FiniteRowClub k μ)
    (h : CutRowData k μ G C) (hd : δ.IsRegular) (he : ∀ ξ < μ, ∃ i, ξ < k i)
    (hbad : ¬ OmegaOneClub k μ) (hS : PcfProject.Stationary S) :
    PcfProject.Stationary (lateFront k S) := by
  obtain ⟨_,_,_,_,_,hE,_,_,_,z⟩ := hf.reservoir h.singular hd h.uncountable h.large
    h.below h.strict h.continuous he h.vertical hbad hS
  exact stationary_mono (lateFront.mono hE) z.late

theorem lateFront.countable (hi : i ∈ lateFront k S) : Order.cof (Iio i) = ℵ₀ := by
  obtain ⟨_,_,_,hω,_⟩ := lateFront.mem_iff.mp hi
  exact hω

theorem FiniteRowClub.pair_inside (hf : FiniteRowClub k μ)
    (h : CutRowData k μ G C) (hd : δ.IsRegular) (hu : ℵ₀ < δ)
    (he : ∀ ξ < μ, ∃ i, ξ < k i) (hbad : ¬ OmegaOneClub k μ)
    (hn : ¬ CutSelfReturn (allLateCuts k) hd hu)
    (hS : PcfProject.Stationary S) (hs : ∀ i ∈ S, Order.cof (Iio i) = ℵ₀) :
    ∃ E ⊆ S, ∃ T D d b p q, T ⊆ lateFront k E ∧ TerminalColumnPair k μ G E T D d b p q := by
  obtain ⟨E,hE,d,w⟩ := hf.nested_of_color h hd hu hn hS hs
  obtain ⟨T,hT,b,r⟩ := hf.nested_of_color h hd hu hn
    (hf.front_any h hd he hbad w.stationary) (fun _ hi => lateFront.countable hi)
  obtain ⟨D,p,q,z⟩ := w.pair r h hd hT
  exact ⟨E,hE,T,D,d,b,p,q,hT,z⟩

theorem FiniteRowClub.pair_alternatives (hf : FiniteRowClub k μ)
    (hm : μ.IsSingular) (hd : δ.IsRegular) (hu : ℵ₀ < δ)
    (hk : ∀ i, δ < k i) (hb : ∀ i, k i < μ)
    (hg : StrictMono k) (hc : ContinuousBelow k)
    (he : ∀ ξ < μ, ∃ i, ξ < k i)
    (hw : ∀ i, pseudopower (omegaStep (k i)) = Order.succ (omegaStep (k i)))
    (hbad : ¬ OmegaOneClub k μ) :
    CutSelfReturn (allLateCuts k) hd hu ∨
      ∃ C G E T D d b p q, CutRowData k μ G C ∧ TerminalColumnPair k μ G E T D d b p q := by
  classical
  refine or_iff_not_imp_left.mpr fun hn => ?_
  letI := point_nonempty hd
  obtain ⟨C,_,G,_,_,_,h,_,_,z⟩ := hf.reservoir hm hd hu hk hb hg hc he hw hbad
    (univ_stationary (cof_ord_toType_ne_aleph0_of_isRegular_of_aleph0_lt hd hu))
  obtain ⟨E,_,T,D,d,b,p,q,_,v⟩ := hf.pair_inside h hd hu he hbad hn z.late
    (fun _ hi => lateFront.countable hi)
  exact ⟨C,G,E,T,D,d,b,p,q,h,v⟩

end InfinitaryCombinatorics.PCF

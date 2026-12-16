import InfinitaryCombinatorics.PCF.FirstBlockExit

/-!
# One original high law bounds its terminal reading by the successor of the actual exit block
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
theorem FirstBlockExit.terminal_floor (w : FirstBlockExit k i j)
    (h : CutRowData k μ G C) (q : TracePlateau k μ G E d)
    (u : CutLaw E i U) (v : FullRowsOn k U i a τ) :
    horizontalRow k 0 j ≤ τ := by
  obtain ⟨ν,hν,hv⟩ := ultra_tcf_indexed (a := horizontalRow k 0)
    (fun t => rowArray_regular h.aleph (t,0)) u.ultra
  have hτ : τ.IsRegular := unique_tcf _ hv v.1 ▸ hν
  apply Order.succ_le_of_lt
  refine lt_of_le_of_ne ?_ fun he => (omegaStep_singular (h.aleph j)).not_isRegular (he.symm ▸ hτ)
  by_contra! hn
  obtain ⟨n,hn⟩ := below_omegaStep hn
  obtain ⟨ρ,hρ,ht,hl⟩ := v.2.2 (max n a) (le_max_right _ _)
  have lb := w.above h q u.ultra (U.eventually_mono u.sites fun _ ht => ht.1) ht hl
  exact hn.not_ge (((finStep_strictMono _).monotone
    (Nat.succ_le_succ (le_max_left n a))).trans (lb.trans hρ))

theorem TraceColumn.exit_floor (z : TraceColumn k E V₁ p)
    (w : NestedTrace k μ G E d) (h : CutRowData k μ G C)
    (hi : i ∈ lateFront k E) (he : FirstBlockExit k i j) :
    horizontalRow k 0 j ≤ p i := by
  obtain ⟨U,a,u,_,τ,ht⟩ := lateFront.mem_iff.mp hi
  exact (he.terminal_floor h w.toTracePlateau u ht).trans_eq (unique_tcf _ ht.1 (z.read w h u))

end InfinitaryCombinatorics.PCF

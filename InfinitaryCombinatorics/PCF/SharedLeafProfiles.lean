import InfinitaryCombinatorics.PCF.SharedLeafOmissions

/-!
# Force low endpoint cofinalities on the original filter, not only on product laws
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {C E H S T X Y : Set (Point δ)} {J U K : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {a m n r R : ℕ}
  {i j : Point δ} {e f : ℕ → Point δ} {x : Point δ → ℕ → Point δ}
  {q : Point δ → Point δ} {b c : ℕ → Cardinal.{u}}
  {L : ℕ → Point δ → Cardinal.{u}}
  {P : ℕ × ℕ → Point δ → Prop} {z : ℕ × ℕ → Prop}

/-- Only cofinality of the supplied profile and its pointwise bound
are used. The ultra extension tests a putative positive set. The
conclusion is on the given ideal J. -/
theorem OmitsFirstBlock.low_profile (p : OmitsFirstBlock k Y i R)
    (ha : ∀ j, ℵ₀ ≤ k j) (hs : ∀ j ∈ Y, (k j).IsSingular)
    (hp : J.IsProper) (hy : J.Eventually Y) (hf : ∀ l < i, J.Eventually fun j => l < j)
    (hb : ∀ j ∈ Y, j < i) (hr : R ≤ r)
    {v : Point δ → Cardinal.{u}} (hv : ∀ l, (v l).IsRegular)
    (hl : J.Eventually fun l => v l < finStep (k l) (n+1))
    (ht : HasTrueCofinality (frame v J) (length (finStep (k i) (r+1)))) :
    J.Eventually fun l => v l < k l := by
  classical
  by_contra hn
  obtain ⟨W,hw,hle,hg⟩ := (SetIdeal.positive_iff_ultra J {l | ¬ v l < k l}).mp hn
  have hu : CutLaw Y i W :=
    ⟨hw,hle _ (J.eventually_mono hy fun l h => ⟨h,hb l h⟩),fun l h => hle _ (hf l h)⟩
  let A (m : ℕ) (l : Point δ) := v l = finStep (k l) (m+1)
  have hx : W.Eventually fun l => ∃ m ∈ Finset.range n, A m l := by
    apply W.eventually_mono (W.eventually_and hg (hle _ (J.eventually_and hy hl)))
    intro l h
    have hlt := (le_of_not_gt h.1).lt_of_ne fun heq =>
      (hs l h.2.1).not_isRegular (heq.symm ▸ hv l)
    obtain ⟨m,hm⟩ := mem_finStep_interval hlt
      (Order.lt_succ_iff.mp (show v l < Order.succ (finStep (k l) n) from
        h.2.2.trans_eq (finStep_succ _ _)))
    exact ⟨m.val,Finset.mem_range.mpr m.isLt,hm⟩
  obtain ⟨m,_,hm⟩ := hw.exists_eventually_of_finset_cover (P := A) (Finset.range n) hx
  have hreg := finStep_regular (ha i) r
  apply p W hu m r hr
  apply tcf_of_eventual_eq hv (fun l => finStep_regular (ha l) m) hw.1 hreg hm
  obtain ⟨u,hinc,hco⟩ := (tcf_iff_strict_sequence hv hp hreg).mp ht
  refine (tcf_iff_strict_sequence hv hw.1 hreg).mpr ⟨u,fun _ _ hx => hle _ (hinc hx),fun y => ?_⟩
  obtain ⟨l,hh⟩ := hco y
  exact ⟨l,hle _ hh⟩

theorem OmitsFirstBlock.low_endpoint (p : OmitsFirstBlock k Y i R)
    (ha : ∀ j, ℵ₀ ≤ k j) (hs : ∀ j ∈ Y, (k j).IsSingular)
    (hp : J.IsProper) (hy : J.Eventually Y) (hf : ∀ l < i, J.Eventually fun j => l < j)
    (hb : ∀ j ∈ Y, j < i) (hr : R ≤ r)
    {g : Point δ → Ordinal.{u}}
    (hl : J.Eventually fun l => (g l).cof < finStep (k l) (n+1))
    (ht : HasTrueCofinality (frame (endpointCofs g) J) (length (finStep (k i) (r+1)))) :
    J.Eventually fun l => (g l).cof < k l := by
  have hx : J.Eventually fun l => endpointCofs g l < finStep (k l) (n+1) := by
    apply J.eventually_mono hl
    intro l hh
    by_cases h : ℵ₀ ≤ (g l).cof
    · rwa [endpointCofs_actual h]
    rw [endpointCofs,cutValue,if_neg h,isRegular_aleph0.cof_ord]
    exact (ha l).trans_lt (lt_finStep_succ _ _)
  refine J.eventually_mono (p.low_profile ha hs hp hy hf hb hr (endpointCofs_regular g) hx ht)
    fun l hh => ?_
  by_cases h : ℵ₀ ≤ (g l).cof
  · rwa [endpointCofs_actual h] at hh
  exact (lt_of_not_ge h).trans_le (ha l)

end InfinitaryCombinatorics.PCF

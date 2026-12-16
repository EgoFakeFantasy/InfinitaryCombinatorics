import InfinitaryCombinatorics.PCF.ProfileReversal

/-!
# Every stationary three-scale landing at a sufficiently late first-block index
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν ρ σ : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i t : Point δ} {C S : Set (Point δ)} {K U : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {a d : ℕ}
  {e : ℕ → Point δ} {c : ℕ → Cardinal.{u}} {L : Ideal (ULift.{u} ℕ)}
  {V : ULift.{u} ℕ → Ideal (Point δ)}
  {f : ℕ → Point δ} {b : ℕ → Cardinal.{u}} {m n R : ℕ}
  {x : Point δ → ℕ → Point δ} {q : Point δ → Point δ}
  {v : Point δ → ℕ → Point δ → Cardinal.{u}} {H : Point δ → Point δ → ℕ}
  {h : Point δ → ℕ}
  {M : Point δ → ℕ}
  {g : Point δ → ℕ}
  {P : Ideal (Point δ × ℕ)}
  {y : ℕ → Point δ → Cardinal.{u}} {A : Point δ → ℕ}
  {V' : Ideal (Point δ × ℕ)}
  {Z : Point δ → ℕ → Point δ → Ordinal.{u}}
  {D : Point δ → Cardinal.{u}} {B : Point δ → ℕ → Cardinal.{u}}
  {R' : ℕ} {T : Set (Point δ)}
  {s : ∀ j, Point (D j) → Section (fun l => finStep (k l) (a+n+1))}
  {Y : Point τ → Section D}
  {F : Point τ → Section (fun l => finStep (k l) (a+n+1))}
  {α : Point τ} {z : Section D} {g' : Point δ → Ordinal.{u}} {r l : ℕ}

/-- The omitted small rows are fixed before all ambient positive rows
and all three input scales. We need not assume r < a+n: any first-block
index below the true length works. -/
theorem OrderedCutSpine.stationary_low_or_alias
    (w : OrderedCutSpine k μ S i a R e x q B)
    (o : FirstGapLadder k μ T i t d e c)
    (h : CutRowData k μ G C) (hS : S ⊆ C) (hi : Order.IsSuccLimit i)
    (hk : K.IsUltrafilterDual) (he : ((Ideal.finiteSet ℕ).pushforward e).Le K) :
    ∃ R', ∀ r ≥ R', ∀ n D τ, SplitRowLength k i a n e x q B K D τ →
      ∀ (s : ∀ j, Point (D j) → Section (fun l => finStep (k l) (a+n+1)))
        (Y : Point τ → Section D) (F : Point τ → Section (fun l => finStep (k l) (a+n+1))),
      (∀ j ∈ range e, RowScale (innerCutLaw x j) (s j)) →
      RowScale K Y → RowScale (K.fubini (innerCutLaw x)) F →
      finStep (k i) (r+1) < τ →
      PcfProject.Stationary {α : Point τ | ∃ (g : Point δ → Ordinal.{u}) (z : Section D),
        SplitCutReadings K (innerCutLaw x) s Y F α z g (k i) (finStep (k i) (r+1)) ∧
        SplitBoundary K (innerCutLaw x) s z g ∧
        ScaleCut (K.fubini (innerCutLaw x)) (flattenScale q s Y) α g ∧
        (((K.fubini (innerCutLaw x)).Eventually fun l => (g l).cof < k l) ∨
          EarlierRowAlias k K x B a n r d c i (endpointCofs (sectionOrd z)))} := by
  obtain ⟨R',ho⟩ := early_flat_omission k i (K.fubini (innerCutLaw x)) a
  refine ⟨R',?_⟩
  intro r hr n D τ p s Y F hs hY hF hl
  refine PcfProject.stationary_mono ?_ (w.profiled_landing h hi he p hs hY hF
    (finStep_regular (h.aleph i) r) (lt_finStep_succ _ _) hl)
  rintro α ⟨_,g,z,hc,hb,hf⟩
  exact ⟨g,z,hc,hb,hf,w.low_or_alias o h hS hk he ho hr hs hc⟩

end InfinitaryCombinatorics.PCF

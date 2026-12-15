import InfinitaryCombinatorics.PCF.TerminalRealization

/-!
# Quantitative forward gap for terminal laws

The alternative at the original cut really respects the given law.
Otherwise the same value is represented at a strictly later cut,
above every finite iterate of the ω-block operation on the original
base. The later cut may lie outside the common club.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k a : Point δ → Cardinal.{u}}
  {i q : Point δ} {C X T Y : Set (Point δ)} {U : Ideal (Point δ)}
  {B : Cardinal.{u} → Set (Point δ)}

def ExactTerminalAt (k : Point δ → Cardinal.{u}) (Y : Set (Point δ))
    (q : Point δ) (τ : Cardinal.{u}) : Prop :=
  StableTerminal k Y q τ ∧ (∀ j < q, omegaStep (k j) < k q) ∧
    GammaRepresentable (k q) (Order.succ (k q).ord.cof) ℵ₀ τ ∧
    k q < τ ∧ τ ≤ pseudopower (k q)

theorem StableTerminal.exact_at (h : StableTerminal k Y q τ)
    (hu : ℵ₀ < δ) (hk : ∀ j, δ < k j) (hg : StrictMono k) (hc : ContinuousBelow k)
    (hs : (k q).IsSingular) (hn : τ ∉ range (horizontalRow k 0)) :
    ExactTerminalAt k Y q τ := by
  have ht := h.representable hu hk hg hc hs hn
  exact ⟨h,h.gap hu hk hg hs hn,ht,ht.2.1,ht.le_pp.trans_eq (ppGammaStrict_cof hs)⟩

def TerminalAlternative (k : Point δ → Cardinal.{u}) (C : Set (Point δ))
    (i : Point δ) (U : Ideal (Point δ)) (τ : Cardinal.{u}) : Prop :=
  (∃ Y ⊆ C, U.Eventually Y ∧ ExactTerminalAt k Y i τ) ∨
    (∃ X ⊆ C ∩ Iio i, U.Eventually X ∧ ∃ q Y, ForwardRealization k X i q τ Y ∧
      ExactTerminalAt k Y q τ ∧ ∀ n : ℕ, omegaStep^[n] (k i) < k q)

theorem CutLaw.terminal_alternative (h : CutLaw C i U)
    (hu : ℵ₀ < δ) (hk : ∀ j, δ < k j)
    (hc : ContinuousBelow k) (hg : StrictMono k)
    (hx : i ∈ StrictLimitPoints C) (hb : ∃ t, τ < k t)
    (ht : HasTrueCofinality (frame (horizontalRow k 0) U) (length τ))
    (hn : τ ∉ range (horizontalRow k 0))
    (hl : ∀ ρ < τ, OnSupport (horizontalRow k 0) C ρ → ρ ∈ range (horizontalRow k 0)) :
    TerminalAlternative k C i U τ := by
  rcases h.terminal_forward hu hk hc hg hx hb ht hn hl with ⟨Y,hy,he,hs⟩|⟨X,hx',he,q,Y,hf⟩
  · have hi := isSuccLimit_of_mem_strictLimitPoints_univ
      (strictLimitPoints_mono (subset_univ C) hx)
    exact Or.inl ⟨Y,hy,he,hs.exact_at hu hk hg hc (hc.singular hg hi hu (hk i)) hn⟩
  exact Or.inr ⟨X,hx',he,q,Y,hf,hf.scale.exact_at hu hk hg hc hf.singular hn,
    hf.scale.iterate hu hk hg hc hf.singular hn hf.further⟩

theorem TerminalAlternative.near (h : TerminalAlternative k C i U τ)
    {n : ℕ} (hle : τ ≤ omegaStep^[n] (k i)) :
    ∃ Y ⊆ C, U.Eventually Y ∧ ExactTerminalAt k Y i τ := by
  rcases h with h|⟨_,_,_,_,_,_,he,hg⟩
  · exact h
  exact (hle.not_gt ((hg n).trans he.2.2.2.1)).elim


end InfinitaryCombinatorics.PCF

import InfinitaryCombinatorics.PCF.SeparatedTops

/-!
# Club-persistent omissions or interleaved prefix maxima

A necessary alternative for a failure of Gitik–Schindler–Shelah,
Sh:805 Theorem 2.7. Both conclusions concern the original terminal
row and genuine missing labels. Neither is ruled out here.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i : Point δ} {C E T : Set (Point δ)} {U : Ideal (Point δ)}
  {B : Cardinal.{u} → Set (Point δ × ℕ)} {d e : ℕ} {D : Set (Point δ)}
  {P : ℕ → Set (Point δ)} {r : ℕ → ℕ}

  {f : ℕ → ℕ} {l : Point δ} {A R : Set (Point δ)}

theorem FiniteRowClub.omissions_or_tops (hf : FiniteRowClub k μ)
    (hm : μ.IsSingular) (hd : δ.IsRegular) (hu : ℵ₀ < δ)
    (hk : ∀ i, δ < k i) (hb : ∀ i, k i < μ)
    (hg : StrictMono k) (hc : ContinuousBelow k)
    (he : ∀ ξ < μ, ∃ i, ξ < k i)
    (hw : ∀ i, pseudopower (omegaStep (k i)) = Order.succ (omegaStep (k i)))

    (hbad : ¬ OmegaOneClub k μ) (hA : IsClub A) :
    ∃ C ⊆ A, ∃ D B P r f, ReceiverData k μ C D B P r f ∧
      ((∃ d, PcfProject.Stationary {l | MarkedTrace k μ B D P r f d l}) ∨
        ∃ E ⊆ D, IsClub E ∧ ∃ R ⊆ E, IsClub R ∧ DominantTrace k μ B E R ∧
          SeparatedDefects k μ R ∧
          PcfProject.Stationary {i ∈ R | ∃ U τ, CutLaw R i U ∧ TerminalDefect k μ U τ ∧
            PrefixTop k E i τ ∧ omegaStep (omegaStep (k i)) < τ}) := by
  obtain ⟨F,hF,S,B',P',r',f',h⟩ := hf.receiver_data hm hd hu hk hb hg hc hw hA
  refine ⟨F,hF,S,B',P',r',f',h,?_⟩
  by_cases hs : PcfProject.Stationary {l ∈ S | PersistentOmission k μ B' S l}
  · exact Or.inl (h.marked hd hu hk hs)
  obtain ⟨W,hW,hwc,Q,hQ,hqc,hdm⟩ :=
    hf.dominant_of_nonstationary hm hd hu hk hb hg hc hw h.club h.system hs
  obtain ⟨Y,hY,hy,htop,hsep⟩ := hdm.separate hd hu hg he hqc
  obtain ⟨Z,hZ,_,_,hst⟩ := hf.stationary_terminal_cuts hm hd hu hk hb hg hc he hw hbad hy
  refine Or.inr ⟨W,hW,hwc,Y,hY.trans hQ,hy,htop,hsep,stationary_mono ?_ hst⟩
  rintro i ⟨hi,_,X,hX,_,_,τ,hlo,hn,_,_,U,hU,hτ,_⟩
  have hcut := hU.enlarge (hX.trans hZ)
  have hdef : TerminalDefect k μ U τ := ⟨hlo,hn,hτ⟩
  exact ⟨strictLimitPoints_subset_of_dirSupClosed hy.dirSupClosed
    (strictLimitPoints_mono hZ hi),U,τ,hcut,hdef,(htop i U τ hcut hdef).2⟩


end InfinitaryCombinatorics.PCF

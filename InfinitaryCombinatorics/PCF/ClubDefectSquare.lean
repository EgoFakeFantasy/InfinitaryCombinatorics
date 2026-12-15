import InfinitaryCombinatorics.PCF.RefinedPrefixTrace

/-!
# Persistent omissions or a strict ω² bound on all missing tail values

The wider trace and the subclub are chosen once, even for
countably cofinal cuts. This is a necessary alternative under
failure, not an unconditional proof of Sh:805, Theorem 2.7.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i j ε : Point δ} {C E T : Set (Point δ)} {U : Ideal (Point δ)}
  {B : Cardinal.{u} → Set (Point δ × ℕ)} {d m n w : ℕ}
  {S : ℕ → Set (Point δ)} {p q : ℕ → ℕ} {A R D X : Set (Point δ)} {γ : Cardinal.{u}}

  {P : ℕ → Set (Point δ)} {r f : ℕ → ℕ} {V : Ideal (Point δ)} {σ : Cardinal.{u}}

theorem FiniteRowClub.omissions_or_square (hf : FiniteRowClub k μ)
    (hm : μ.IsSingular) (hd : δ.IsRegular) (hu : ℵ₀ < δ)
    (hk : ∀ i, δ < k i) (hb : ∀ i, k i < μ)
    (hg : StrictMono k) (hc : ContinuousBelow k)
    (he : ∀ ξ < μ, ∃ i, ξ < k i)
    (hw : ∀ i, pseudopower (omegaStep (k i)) = Order.succ (omegaStep (k i)))
    (hbad : ¬ OmegaOneClub k μ) (hA : IsClub A) :
    ∃ C ⊆ A, ∃ D B P r f, ReceiverData k μ C D B P r f ∧
      ((∃ d, PcfProject.Stationary {l | MarkedTrace k μ B D P r f d l}) ∨
        ∃ E ⊆ D, IsClub E ∧ ∃ R ⊆ E, IsClub R ∧ DominantTrace k μ B E R ∧
          SeparatedDefects k μ R ∧ ∃ T ⊆ R, IsClub T ∧ SharpDefects k μ B R T ∧
          PcfProject.Stationary {i ∈ T | ∃ U τ, CutLaw T i U ∧ TerminalDefect k μ U τ ∧
            PrefixTop k E i τ ∧ omegaSquareStep (k i) < τ}) := by
  obtain ⟨F,hF,S,B',P',r',f',h,ha⟩ :=
    hf.omissions_or_tops hm hd hu hk hb hg hc he hw hbad hA
  refine ⟨F,hF,S,B',P',r',f',h,?_⟩
  rcases ha with hlo|⟨Y,hY,hy,Z,hZ,hz,hdom,hsep,_⟩
  · exact Or.inl hlo
  obtain ⟨W,hW,hc',hr⟩ :=
    h.reflect_subclub hd hu hk hg hc hw hz (hZ.trans hY)
  have hs := hdom.sharp hu hk hc hg hw h.system hZ hW hc' hr
  obtain ⟨Q,hQ,_,_,hst⟩ := hf.stationary_terminal_cuts hm hd hu hk hb hg hc he hw hbad hc'
  refine Or.inr ⟨Y,hY,hy,Z,hZ,hz,hdom,hsep,W,hW,hc',hs,stationary_mono ?_ hst⟩
  rintro i ⟨hi,_,X,hX,_,_,τ,hlo,hn,_,_,U,hU,hτ,_⟩
  have hcut := hU.enlarge (hX.trans hQ)
  have hdef : TerminalDefect k μ U τ := ⟨hlo,hn,hτ⟩
  exact ⟨strictLimitPoints_subset_of_dirSupClosed hc'.dirSupClosed
    (strictLimitPoints_mono hQ hi),U,τ,hcut,hdef,(hdom _ _ _ (hcut.enlarge hW) hdef).2.1,
    (hs _ _ _ hcut hdef).1⟩

end InfinitaryCombinatorics.PCF

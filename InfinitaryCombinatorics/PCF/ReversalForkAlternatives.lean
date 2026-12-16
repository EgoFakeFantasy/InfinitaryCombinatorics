import InfinitaryCombinatorics.PCF.OriginalFork

/-!
# Global dichotomy at the original quantifiers; the fork is a residual case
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
  {W : Point δ → Ideal (Point δ)} {s : ℕ → Point δ → Point δ} {l : ℕ}
  {A : Type u} {J' : Ideal A} {p : A → Point δ × ℕ}
  {r m g : ℕ → ℕ} {z : Point δ → Point δ} {B : Point δ → ℕ}
  {τ₀ : Cardinal.{u}} {r₀ : ℕ}
  {f : ℕ → Cardinal.{u}} {o : A → Point δ} {y : A → ℕ}
def ForkSites (k : Point δ → Cardinal.{u}) (E T : Set (Point δ)) : Set (Point δ) :=
  {i | ∃ U a z t g τ, U ∈ HighContact k T a i ∧ OriginalFork k E T i U z t g τ}

theorem ReversalSystem.forks (v : ReversalSystem k μ E T D a W s)
    (h : CutRowData k μ G C) (hS : S ⊆ T) (hs : PcfProject.Stationary S) :
    PcfProject.Stationary (ForkSites k E S) := by
  refine stationary_mono ?_ (v.witness hS hs)
  rintro i ⟨_,U,b,hb,hr⟩
  have u : U ∈ HighContact k T b i := ⟨hb.1.enlarge hS,hb.2⟩
  obtain ⟨m,r,f,B,z,p⟩ := v.inner.packet h u hr
  obtain ⟨t,g,τ,w⟩ := p.fork h
  exact ⟨U,b,z,t,g,τ,hb,hb.1,w.diverge,w.source,w.ordered,w.left,w.centre,w.right,w.gap⟩

theorem FiniteRowClub.fork_alternatives (hf : FiniteRowClub k μ)
    (hm : μ.IsSingular) (hd : δ.IsRegular) (hu : ℵ₀ < δ)
    (hk : ∀ i, δ < k i) (hb : ∀ i, k i < μ)
    (hg : StrictMono k) (hc : ContinuousBelow k)
    (he : ∀ ξ < μ, ∃ i, ξ < k i)
    (hw : ∀ i, pseudopower (omegaStep (k i)) = Order.succ (omegaStep (k i)))
    (hbad : ¬ OmegaOneClub k μ) :
    CutSelfReturn (allLateCuts k) hd hu ∨
      ∃ E T, PcfProject.Stationary E ∧ PcfProject.Stationary T ∧
        ∀ S ⊆ T, PcfProject.Stationary S → PcfProject.Stationary (ForkSites k E S) := by
  rcases hf.reversal_alternatives hm hd hu hk hb hg hc he hw hbad with
    hv | ⟨C,E,G,d,T,D,a,W,s,h,_,v⟩
  · exact .inl hv
  exact .inr ⟨E,T,v.source,v.middle,fun _ hS hs => v.forks h hS hs⟩

end InfinitaryCombinatorics.PCF

import InfinitaryCombinatorics.PCF.OwnerProduct

/-!
# A projected return to any original raw packet gives a forbidden tail readout
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ χ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {C E H S T X Y : Set (Point δ)} {J U : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {a m n R : ℕ}
  {i j : Point δ} {e f : ℕ → Point δ} {x : Point δ → ℕ → Point δ}
  {q : Point δ → Point δ} {b c : ℕ → Cardinal.{u}}
  {L : ℕ → Point δ → Cardinal.{u}}
  {P : ℕ × ℕ → Point δ → Prop} {z : ℕ × ℕ → Prop}
  {Z : Set (Point δ)} {N : ℕ}
  {r : ℕ → ℕ} {h t : Point δ → ℕ} {g : ℕ → Point δ → Ordinal.{u}}
  {p y y' : Point δ → Cardinal.{u}} {D : Point δ → Ideal (Point δ)}
  {d : ℕ → ProfileRequest k e x L c a R}

theorem SharedCutWitness.outside_raw (w : SharedCutWitness k G E T X Y i a R e x q L b c z)
    (hy : Z ⊆ Y) (hk : ∀ j, ℵ₀ ≤ k j)
    (hu : U.IsUltrafilterDual) (he : ((Ideal.finiteSet ℕ).pushforward e).Le U)
    (hp : ∀ j, (p j).IsRegular)
    (hv : U.Eventually fun j => p j ∈ ownerSpectrum Z q (horizontalRow k n) j)
    (hN : R ≤ N) :
    ¬HasTrueCofinality (frame p U) (length (finStep (k i) (N+1))) := by
  intro ht
  have hr (l) : (horizontalRow k n l).IsRegular := rowArray_regular hk (l,n)
  obtain ⟨D,hD,hw,hz,ho⟩ := ownerSpectrum.sum hr hp hu.1 hv
  have ha : ((Ideal.finiteSet ℕ).pushforward e).Le ((U.fubini D).pushforward q) := by
    rw [hw.project]
    exact he
  have hf := w.cell_tail hy hz ha
  have hl : CutLaw Y i (U.fubini D) := ⟨hu.fubini D hD,(U.fubini D).eventually_mono hz
    (fun l h' => ⟨hy h',w.below _ (hy h')⟩),hf⟩
  have htrue := (ho _).mp ht
  cases n with
  | succ n => exact w.omitted _ hl n _ hN htrue
  | zero =>
    have hl' : CutLaw X i (U.fubini D) := ⟨hl.ultra,(U.fubini D).eventually_mono hl.sites
      (fun _ h' => ⟨w.trimmed.pool h'.1,h'.2⟩),hf⟩
    obtain ⟨τ,hτ,hh,_⟩ := w.top _ hl'
    exact ((finStep_lt_omegaStep (k i) (N+1)).trans
      ((lt_omegaStep _).trans hh)).ne (unique_tcf _ htrue hτ)

end InfinitaryCombinatorics.PCF

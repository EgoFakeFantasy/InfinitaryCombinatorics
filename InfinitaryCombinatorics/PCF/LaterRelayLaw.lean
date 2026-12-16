import InfinitaryCombinatorics.PCF.CommonRowTest

/-!
# One anchor forces the whole carrier into every later relay law
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν κ : Cardinal.{u}} {k b : Point δ → Cardinal.{u}}
  {i j : Point δ} {E Q T S C : Set (Point δ)} {U : Ideal (Point δ)}
  {V : Point δ → Ideal (Point δ)} {G : Cardinal.{u} → Set (Point δ × ℕ)}
  {n m : ℕ} {D : Set (Iio i)} {I : Type u} {K : Ideal I} {e : I → Point δ} {v : I → ℕ}
  {F : Cardinal.{u} → Cardinal.{u}}
  {A H : Set (Point δ)} {g : Point δ → Point δ} {w : Point κ → Point δ}
  {d : ℕ} {X Y : Set (Point δ)} {l : Point δ} {r : I → Point δ × ℕ}
  {P R : Finset Cardinal.{u}} {x : Point δ} {z : Point δ → ℕ}
theorem RawRowCarrier.later (p : RawRowCarrier k G Q P x Y z) (h : CutRowData k μ G C)
    (hq : Q ⊆ E) (a : PrefixRelay k μ G E Q j U ν) (hx : x < j) :
    CutLaw Y j U := by
  have hm : U.Eventually fun l => ∀ γ ∈ P, (l,0) ∉ G γ := by
    refine finite_site_tests (P₁ := fun γ l => (l,0) ∉ G γ) ?_
    intro γ hγ
    have hy := (p.sites x).mp p.anchor
    apply (a.cut.ultra.eventually_or_eventually_not _).resolve_left
    intro hv
    have hs := a.test γ (terminal_tcf_support h.aleph h.size a.cut.ultra a.value hv)
    exact hy.2 γ hγ (hs (a.cover x (hq hy.1) hx))
  exact ⟨a.cut.ultra,U.eventually_mono (U.eventually_and a.cut.sites hm)
    (fun l hl => ⟨(p.sites l).mpr ⟨hl.1.1,hl.2⟩,hl.1.2⟩),a.cut.finalSeg⟩

/-- No later site need lie on a frozen local club to carry Y. -/
theorem RawRowCarrier.join (p : RawRowCarrier k G Q P x Y z) (h : CutRowData k μ G C)
    (hq : Q ⊆ E) (a : RelayTable k μ G E Q V b)
    (hU : CutLaw (relaySites k μ G E Q) j U) (hx : x < j) :
    CutLaw Y j (U.fubini V) := by
  have hf := a.join hU
  refine ⟨hf.ultra,?_,hf.finalSeg⟩
  apply U.eventually_mono (U.eventually_and hU.sites (hU.finalSeg x hx))
  rintro l ⟨⟨hl,hle⟩,hxl⟩
  have hw := p.later h hq (a.active _ hl) hxl
  exact (V l).eventually_mono hw.sites
    fun t ht => ⟨ht.1,(show t < l from ht.2).trans (show l < j from hle)⟩

end InfinitaryCombinatorics.PCF

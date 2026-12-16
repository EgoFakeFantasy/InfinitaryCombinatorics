import InfinitaryCombinatorics.PCF.FirstBlockScreen

/-!
# Persistence of the full first-gap data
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

theorem FirstGapLadder.all_positive (p : FirstGapLadder k μ S i t a e c)
    (h : CutRowData k μ G C) (hi : Order.cof (Iio i) = ℵ₀)
    (hs : ∀ m, (k (e m)).IsSingular) :
    ∃ f b, range f ⊆ range e ∧ FirstGapLadder k μ S i t a f c ∧
      (∀ m, (k (f m)).IsSingular) ∧
      StationRowLadder k S i (fun _ _ => True) (fun n _ => n+1) f b ∧
      ∀ n, b (a+n) = c (n+1) := by
  obtain ⟨f,b,w,hf⟩ := p.screen h hi
  have hx (m) : f m ∈ S ∩ Iio i ∧ (k (f m)).IsSingular := by
    obtain ⟨l,hl⟩ := (w.sites m).1
    exact hl ▸ And.intro (p.sites l) (hs l)
  have hJ : ((Ideal.finiteSet ℕ).pushforward f).IsProper := Ideal.finiteSet_isProper.pushforward _
  have hw (n) := p.toStationRowLadder.slot_extension h.aleph hJ hf n
  have p' : StationRowLadder k S i (fun _ _ => True) (aboveSlot a) f c :=
    ⟨w.increasing,fun m => (hx m).1,w.finalSeg,w.tests,hw,
      fun U hu he => p.stable U hu (fun A hA => he _ (hf A hA))⟩
  refine ⟨f,b,range_subset_iff.mpr (fun l => (w.sites l).1),
    ⟨⟨p',p.higher,p.late,p.width⟩,p.later,p.first,p.address,p.lower,p.large⟩,
    fun m => (hx m).2,⟨w.increasing,fun m => (hx m).1,w.finalSeg,w.tests,w.actual,w.stable⟩,?_⟩
  intro n
  exact unique_tcf _ (w.actual (a+n)) (hw (n+1))

end InfinitaryCombinatorics.PCF

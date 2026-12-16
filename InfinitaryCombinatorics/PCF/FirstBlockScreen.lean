import InfinitaryCombinatorics.PCF.HeightPaletteTransfer
import InfinitaryCombinatorics.PCF.PrescribedStation
import InfinitaryCombinatorics.PCF.ScaleCutOmission

/-!
# A single Fréchet restriction reading the entire positive axis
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

/-- Keep the terminal and all previously secured late values. In
addition, decide all earlier positive rows on the *same* restriction. -/
theorem FirstGapLadder.screen (p : FirstGapLadder k μ S i t a e c)
    (h : CutRowData k μ G C) (hi : Order.cof (Iio i) = ℵ₀) :
    ∃ f b, StationRowLadder k (range e) i (fun _ _ => True) (fun n _ => n+1) f b ∧
      ((Ideal.finiteSet ℕ).pushforward e).Le ((Ideal.finiteSet ℕ).pushforward f) := by
  obtain ⟨V,hv,hl⟩ := exists_ultrafilterDual_ideal_extending _
    (Ideal.finiteSet_isProper (I := ℕ) |>.pushforward e)
  have hv' : CutLaw (range e) i V :=
    ⟨hv,hl _ ((Ideal.finiteSet ℕ).eventually_of_forall fun m =>
      ⟨mem_range_self m,(p.sites m).2⟩),fun j hj => hl _ (p.finalSeg _ hj)⟩
  obtain ⟨f,b,w,_⟩ := hv'.prescribed_station h hi (M := fun _ _ => True)
    (fun _ => V.eventually_of_forall fun _ => trivial) (fun n _ => n+1)
    (fun _ : Unit => fun _ => True) (fun _ => V.eventually_of_forall fun _ => trivial)
  refine ⟨f,b,w,?_⟩
  intro A hA
  change {m | A (e m)}.Finite at hA
  change {m | A (f m)}.Finite
  refine ((hA.image e).preimage w.increasing.injective.injOn).subset ?_
  intro m hm
  obtain ⟨l,hl'⟩ := (w.sites m).1
  exact ⟨l,show A (e l) from hl'.symm ▸ (show A (f m) from hm),hl'⟩

end InfinitaryCombinatorics.PCF

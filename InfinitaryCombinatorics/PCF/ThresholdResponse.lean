import InfinitaryCombinatorics.PCF.ThresholdStage

/-!
# A direct same-law consumer, with no exchange of the two Fubini limits
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν ρ σ : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i t : Point δ} {C S : Set (Point δ)} {K U : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {a d : ℕ}
  {e : ℕ → Point δ} {c : ℕ → Cardinal.{u}} {L : Ideal (ULift.{u} ℕ)}
  {V : ULift.{u} ℕ → Ideal (Point δ)}

def ThresholdResponse (k : Point δ → Cardinal.{u}) (i : Point δ)
    (U : Ideal (Point δ)) (σ τ : Cardinal.{u}) : Prop :=
  (σ = τ ∧ HasTrueCofinality (frame (rowArray k) (rowRectangle U)) (length τ)) ∨
  ∃ (ρ ζ : Cardinal.{u}) (g : Point δ → ℕ), k i < ρ ∧ ρ ≤ σ ∧ ρ < ζ ∧ ζ ≤ τ ∧
    HeightDiverges U g ∧ HasTrueCofinality (frame (pairedRow k g) U) (length ρ) ∧
    HasTrueCofinality (frame (pairedRow k (fun j => g j+1)) U) (length ζ) ∧
    (ρ < σ → ∃ (ξ : Cardinal.{u}) (f : Point δ → ℕ),
      ρ < ξ ∧ ξ ≤ τ ∧ HeightDiverges U f ∧ (U.Eventually fun j => f j ≤ g j) ∧
      HasTrueCofinality (frame (pairedRow k (fun j => f j-1)) U) (length ξ) ∧
      HasTrueCofinality (frame (pairedRow k f) U) (length ρ))

theorem ThresholdStage.response (z : ThresholdStage k i U σ τ) (hu : U.IsUltrafilterDual)
    (hi : k i < σ) : ThresholdResponse k i U σ τ := by
  rcases z with ⟨ρ,hρ,hl,_,hd⟩|hh|⟨_,_,g,hg⟩
  · obtain ⟨f,g,hf,hg,hfg,ht,ht',ξ,ζ,hξ,hξ',hζ,hζ',h₁,h₂⟩ := hd.adjacent hu
    exact Or.inr ⟨ρ,ζ,g,hρ,hl.le,hζ,hζ',hg,ht',h₂,fun _ => ⟨ξ,f,hξ,hξ',hf,hfg,h₁,ht⟩⟩
  · exact Or.inl hh
  obtain ⟨ζ,hζ,hζ',ht⟩ := hg.next hu (fun _ h => h)
  exact Or.inr ⟨σ,ζ,g,hi,le_rfl,hζ,hζ',hg.diverges,hg.scale,ht,
    fun hσ => (lt_irrefl _ hσ).elim⟩

/-- If a prescribed ideal does not have a rectangular scale at the
terminal value, some extending law must see a strict up-jump. -/
theorem ThresholdStage.upward (z : ThresholdStage k i K σ τ)
    (hne : ¬ HasTrueCofinality (frame (rowArray k) (rowRectangle K)) (length τ))
    (hi : k i < σ) (hk : ∀ j, ℵ₀ ≤ k j) :
    ∃ (V : Ideal (Point δ)) (ρ ζ : Cardinal.{u}) (g : Point δ → ℕ),
      V.IsUltrafilterDual ∧ K.Le V ∧ k i < ρ ∧ ρ ≤ σ ∧ ρ < ζ ∧ ζ ≤ τ ∧ HeightDiverges V g ∧
      HasTrueCofinality (frame (pairedRow k g) V) (length ρ) ∧
      HasTrueCofinality (frame (pairedRow k (fun j => g j+1)) V) (length ζ) := by
  have hh {J : Ideal (Point δ)} {ρ : Cardinal.{u}} {g : Point δ → ℕ}
      (he : K.Le J) (hρ : k i < ρ) (hl : ρ ≤ σ) (hw : FloorWall k J ρ τ true g) :
      ∃ (V : Ideal (Point δ)) (ζ : Cardinal.{u}),
        V.IsUltrafilterDual ∧ K.Le V ∧ k i < ρ ∧ ρ ≤ σ ∧ ρ < ζ ∧ ζ ≤ τ ∧ HeightDiverges V g ∧
        HasTrueCofinality (frame (pairedRow k g) V) (length ρ) ∧
        HasTrueCofinality (frame (pairedRow k (fun j => g j+1)) V) (length ζ) := by
    obtain ⟨V,hv,hj⟩ := exists_ultrafilterDual_ideal_extending _ hw.proper
    obtain ⟨ζ,hζ,hζ',ht⟩ := hw.next hv hj
    exact ⟨V,ζ,hv,Ideal.le_trans he hj,hρ,hl,hζ,hζ',fun n => hj _ (hw.diverges n),
      hw.read hk hv.1 hj,ht⟩
  rcases z with ⟨ρ,hρ,hl,_,R,_,g,_,_,_,hw⟩|ht|⟨_,_,g,hw⟩
  · obtain ⟨V,ζ,hV⟩ := hh (K.le_localize R) hρ hl.le hw
    exact ⟨V,ρ,ζ,g,hV⟩
  · exact (hne ht.2).elim
  obtain ⟨V,ζ,hV⟩ := hh (fun _ h => h) hi le_rfl hw
  exact ⟨V,σ,ζ,g,hV⟩

end InfinitaryCombinatorics.PCF

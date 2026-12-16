import InfinitaryCombinatorics.PCF.FloorWall

/-!
# Two opposite adjacent jumps at the same spectral floor
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν ρ : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i t : Point δ} {C S : Set (Point δ)} {J K U : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {a n d : ℕ}
  {e : ℕ → Point δ} {c : ℕ → Cardinal.{u}} {f g : Point δ → ℕ}
  {W : Ideal (Point δ × ℕ)}

def FloorDip (k : Point δ → Cardinal.{u}) (K : Ideal (Point δ)) (ρ τ : Cardinal.{u}) : Prop :=
  ∃ (R : Set (Point δ)) (f g : Point δ → ℕ), ¬ K.Small R ∧
    ((K.localize R).Eventually fun j => f j ≤ g j) ∧
    FloorWall k (K.localize R) ρ τ false f ∧ FloorWall k (K.localize R) ρ τ true g

/-- If the starting ideal is already dual to an ultrafilter, the two
walls hold on that very law, not an ultrafilter on some thinned ladder. -/
theorem FloorDip.same_law (z : FloorDip k U ρ τ) (hu : U.IsUltrafilterDual) :
    ∃ f g, (U.Eventually fun j => f j ≤ g j) ∧
      FloorWall k U ρ τ false f ∧ FloorWall k U ρ τ true g := by
  obtain ⟨R,f,g,hr,hfg,hf,hg⟩ := z
  have he : U.Eventually R := (hu.small_or_compl_small _).resolve_left hr
  have eq : U.localize R = U := by
    have h₁ : (U.localize R).Le U := localize_le (fun _ h => h) he
    have h₂ := U.le_localize R
    exact Ideal.ext fun T => ⟨h₁ T,h₂ T⟩
  rw [eq] at hfg hf hg
  exact ⟨f,g,hfg,hf,hg⟩

theorem RectangleFloor.dip (q : RectangleFloor k K ρ (c 0))
    (h : CutRowData k μ G C) (p : FirstGapLadder k μ S i t a e c)
    (he : ((Ideal.finiteSet ℕ).pushforward e).Le K) (hρ : ρ < horizontalRow k 0 t) :
    FloorDip k K ρ (c 0) := by
  obtain ⟨b,hb⟩ := p.floor_misses h he hρ
  let R := floorSites (G ρ) b
  let J := K.localize R
  have hj : J.IsProper := q.domain h b
  have hl : K.Le J := K.le_localize R
  have hm : J.Eventually R := K.subset_small K.empty_small fun _ hh => hh.1 hh.2
  obtain ⟨f,hf,hh⟩ := first_floor_hit hm (fun m h' => hl _ (hb m h'))
  have hz := p.floor_ends h (Ideal.le_trans he hl) (hρ.trans_le p.large)
  obtain ⟨g,hg,hw⟩ := divergent_last_fibre (D := fun j n => (j,n+1) ∈ G ρ) hz
    (J.eventually_mono hh fun _ hx => hx.1) hf
  refine ⟨R,f,g,(K.localize_isProper_iff R).mp hj,?_,q.left_wall h hj hl hf hh,
    q.right_wall h hj hl hg hw⟩
  exact J.eventually_mono (J.eventually_and hh hw) fun j hx =>
    le_of_not_gt fun hn => hx.2.2 _ hn hx.1.1

theorem FloorDip.adjacent (z : FloorDip k U ρ τ) (hu : U.IsUltrafilterDual) :
    ∃ f g : Point δ → ℕ, HeightDiverges U f ∧ HeightDiverges U g ∧
      (U.Eventually fun j => f j ≤ g j) ∧
      HasTrueCofinality (frame (pairedRow k f) U) (length ρ) ∧
      HasTrueCofinality (frame (pairedRow k g) U) (length ρ) ∧
      ∃ ξ ζ, ρ < ξ ∧ ξ ≤ τ ∧ ρ < ζ ∧ ζ ≤ τ ∧
        HasTrueCofinality (frame (pairedRow k (fun j => f j-1)) U) (length ξ) ∧
        HasTrueCofinality (frame (pairedRow k (fun j => g j+1)) U) (length ζ) := by
  obtain ⟨f,g,hle,hf,hg⟩ := z.same_law hu
  obtain ⟨ξ,hξ,hξ',ht⟩ := hf.previous hu (fun _ h => h)
  obtain ⟨ζ,hζ,hζ',ht'⟩ := hg.next hu (fun _ h => h)
  exact ⟨f,g,hf.diverges,hg.diverges,hle,hf.scale,hg.scale,ξ,ζ,hξ,hξ',hζ,hζ',ht,ht'⟩

end InfinitaryCombinatorics.PCF

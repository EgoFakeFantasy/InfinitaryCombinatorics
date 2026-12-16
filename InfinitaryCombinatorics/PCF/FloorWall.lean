import InfinitaryCombinatorics.PCF.FloorEntry

/-!
# Exact scale on a wall and strict inequalities on its entire outer side
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν ρ : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i t : Point δ} {C S : Set (Point δ)} {J K U : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {a n d : ℕ}
  {e : ℕ → Point δ} {c : ℕ → Cardinal.{u}} {f g : Point δ → ℕ}
  {W : Ideal (Point δ × ℕ)}

/-- With right = true this is a last hit; with right = false, a first
late hit. Comparisons are readings at the same extending ultrafilter. -/
structure FloorWall (k : Point δ → Cardinal.{u}) (J : Ideal (Point δ))
    (ρ τ : Cardinal.{u}) (right : Bool) (g : Point δ → ℕ) : Prop where
  proper : J.IsProper
  diverges : HeightDiverges J g
  scale : HasTrueCofinality (frame (pairedRow k g) J) (length ρ)
  outside : ∀ U : Ideal (Point δ), U.IsUltrafilterDual → J.Le U → ∀ f : Point δ → ℕ,
    HeightDiverges U f → (U.Eventually fun j => if right then g j < f j else f j < g j) →
    ∃ ν, ρ < ν ∧ ν ≤ τ ∧ HasTrueCofinality (frame (pairedRow k f) U) (length ν)

theorem FloorWall.read {right : Bool} (z : FloorWall k J ρ τ right g)
    (hk : ∀ j, ℵ₀ ≤ k j) (hu : U.IsProper) (he : J.Le U) :
    HasTrueCofinality (frame (pairedRow k g) U) (length ρ) :=
  slope_extension (fun j => finStep_regular (hk j) _) z.proper hu he z.scale

theorem FloorWall.previous (z : FloorWall k J ρ τ false g)
    (hu : U.IsUltrafilterDual) (he : J.Le U) :
    ∃ ν, ρ < ν ∧ ν ≤ τ ∧
      HasTrueCofinality (frame (pairedRow k (fun j => g j-1)) U) (length ν) := by
  refine z.outside U hu he (fun j => g j-1) (fun n => he _ ?_) (he _ ?_)
  · exact J.eventually_mono (z.diverges (n+1)) fun j hj => show n < g j-1 by omega
  exact J.eventually_mono (z.diverges 0) fun j hj => show g j-1 < g j by omega

theorem FloorWall.next (z : FloorWall k J ρ τ true g)
    (hu : U.IsUltrafilterDual) (he : J.Le U) :
    ∃ ν, ρ < ν ∧ ν ≤ τ ∧
      HasTrueCofinality (frame (pairedRow k (fun j => g j+1)) U) (length ν) :=
  z.outside U hu he (fun j => g j+1)
    (fun n => he _ (J.eventually_mono (z.diverges n) fun _ hj => Nat.lt_succ_of_lt hj))
    (U.eventually_of_forall fun _ => Nat.lt_succ_self _)

theorem RectangleFloor.right_wall (q : RectangleFloor k K ρ τ)
    (h : CutRowData k μ G C) (hj : J.IsProper) (he : K.Le J)
    (hd : HeightDiverges J g)
    (hh : J.Eventually fun j => (j,g j+1) ∈ G ρ ∧ ∀ m > g j, (j,m+1) ∉ G ρ) :
    FloorWall k J ρ τ true g := by
  refine ⟨hj,hd,q.scale h hj he hd (J.eventually_mono hh fun _ hx => hx.1),
    fun V hv hl f hf hg => ?_⟩
  apply q.off h hv (Ideal.le_trans he hl) hf
  exact V.eventually_mono (V.eventually_and
    (hl _ hh : V.Eventually fun j => (j,g j+1) ∈ G ρ ∧ ∀ m > g j, (j,m+1) ∉ G ρ) hg)
    fun _ hx => hx.1.2 _ hx.2

theorem RectangleFloor.left_wall (q : RectangleFloor k K ρ τ)
    (h : CutRowData k μ G C) (hj : J.IsProper) (he : K.Le J)
    (hd : HeightDiverges J f) {b : ℕ}
    (hh : J.Eventually fun j => (j,f j+1) ∈ G ρ ∧ ∀ m ≥ b, m < f j → (j,m+1) ∉ G ρ) :
    FloorWall k J ρ τ false f := by
  refine ⟨hj,hd,q.scale h hj he hd (J.eventually_mono hh fun _ hx => hx.1),
    fun V hv hl g hg hf => ?_⟩
  apply q.off h hv (Ideal.le_trans he hl) hg
  exact V.eventually_mono (V.eventually_and
    (hl _ hh : V.Eventually fun j => (j,f j+1) ∈ G ρ ∧ ∀ m ≥ b, m < f j → (j,m+1) ∉ G ρ)
    (V.eventually_and (hg b) hf)) fun _ hx => hx.1.2 _ hx.2.1.le hx.2.2

end InfinitaryCombinatorics.PCF

import InfinitaryCombinatorics.PCF.AnchoredWalk

/-!
# Site-dependent walk lengths and site-dependent kernels
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν γ : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i j : Point δ} {C E T R D : Set (Point δ)} {U : Ideal (Point δ)}
  {B : Cardinal.{u} → Set (Point δ × ℕ)} {n d N : ℕ}
  {P : ℕ → Set (Point δ)} {r f : ℕ → ℕ} {V : Point δ → Ideal (Point δ)}
  {b : Point δ → Cardinal.{u}} {s : Point δ → ULift.{u} ℕ → Cardinal.{u}}
  {F : Set Cardinal.{u}} {Z Y : Set ℕ} {L : Ideal (ULift.{u} ℕ)}
  {K : Ideal (Point δ × ℕ)}
  {A X : Set (Point δ)} {W : Ideal (Point δ)} {a : ULift.{u} ℕ → Cardinal.{u}}
  {x : ℕ → Point δ} {z : ℕ → Set ℕ} {q : ℕ → Cardinal.{u}}
  {Y₀ : ℕ → Set (Point δ)} {a₀ : ℕ → Cardinal.{u}} {d₀ : ℕ}
  {H : ℕ → Point δ → Ideal (Point δ)} {c : ℕ → Point δ → Cardinal.{u}}
  {s₀ : ℕ → Point δ} {κ : Cardinal.{u}} {R₀ : Set (Point δ)}
  {J : Point δ → ℕ → Point δ → Ideal (Point δ)}
  {M : Point δ → ℕ} {Z₀ : Point δ → Ideal (Point δ)}
/-- Both the duration and the sequence of kernels can vary with the
emitting site. There is no common finite upper bound on durations. -/
def scheduledReturn (V : Point δ → Ideal (Point δ))
    (J : Point δ → ℕ → Point δ → Ideal (Point δ)) (M : Point δ → ℕ)
    (j : Point δ) : Ideal (Point δ) :=
  anchorWalk (J j) (V j) (M j)

structure SaturatedEmission (μ : Cardinal.{u}) (B : Cardinal.{u} → Set (Point δ × ℕ))
    (Y₀ : ℕ → Set (Point δ)) (i : Point δ) (U : Ideal (Point δ))
    (V : Point δ → Ideal (Point δ)) : Prop where
  law : ∀ j l, CutLaw (Y₀ l) i (V j)
  emit : U.Eventually fun j => SaturatedSiteLaw μ B Y₀ i j (V j)

theorem SaturatedEmission.schedule (h : SaturatedEmission μ B Y₀ i U V)
    (hh : ∀ j m, UniversalAnchorKernel μ B Y₀ i (J j m)) (M : Point δ → ℕ) :
    SaturatedEmission μ B Y₀ i U (scheduledReturn V J M) :=
  ⟨fun j l => anchorWalk.cut (h.law j) (hh j) (M j) l,
    U.eventually_mono h.emit fun j hj => (hj.walk (hh j) (M j)).1⟩

theorem SaturatedEmission.join (h : SaturatedEmission μ B Y₀ i U V)
    (hu : U.IsUltrafilterDual) (l : ℕ) :
    CutLaw (Y₀ l) i (U.fubini V) :=
  ⟨hu.fubini V (fun j => (h.law j l).ultra),
    (Ideal.fubini_eventually_iff U V _).mpr (U.eventually_of_forall fun j => (h.law j l).sites),
    fun t ht => (Ideal.fubini_eventually_iff U V _).mpr
      (U.eventually_of_forall fun j => (h.law j l).finalSeg t ht)⟩

end InfinitaryCombinatorics.PCF

import InfinitaryCombinatorics.PCF.FirstGapRigidity
import InfinitaryCombinatorics.PCF.RawSlab

/-!
# Two full wedges on the same unthinned ladder
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν χ : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i t : Point δ} {C S : Set (Point δ)} {U : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {a n : ℕ}
  {e : ℕ → Point δ} {c : ℕ → Cardinal.{u}}
  {r : Point δ → ℕ → Point δ × ℕ} {D : ℕ → ℕ}

def fastHeights (a : ℕ) (j : Point δ) (n : ℕ) : Point δ × ℕ := (j,a+n+1)

noncomputable section

def fastStations (e : ℕ → Point δ) (a : ℕ)
    (j : Point δ) (n : ℕ) : Point δ × ℕ := (e n,a+Function.invFun e j+1)

def slopeIdeal (e : ℕ → Point δ) (r : Point δ → ℕ → Point δ × ℕ)
    (D : ℕ → ℕ) : Ideal (Point δ × ℕ) :=
  heightSlab ((Ideal.finiteSet ℕ).pushforward e) r (D ∘ Function.invFun e)

end

/-- Above the first graph, station x is late and height y is at least D x.
Below the other one the roles are reversed. There is no assertion on the middle band. -/
def SeparatedSlopes (k : Point δ → Cardinal.{u}) (e : ℕ → Point δ) (a : ℕ)
    (τ ν : Cardinal.{u}) : Prop :=
  ∃ D : ℕ → ℕ, StrictMono D ∧ (∀ x, x < D x) ∧
    HasTrueCofinality (frame (rowArray k) (slopeIdeal e (fastHeights a) D)) (length τ) ∧
    HasTrueCofinality (frame (rowArray k) (slopeIdeal e (fastStations e a) D)) (length ν)

theorem slope_tail {P : Point δ → Prop}
    (hp : ∃ b, ∀ m ≥ b, P (e m)) :
    ((Ideal.finiteSet ℕ).pushforward e).Eventually P := by
  obtain ⟨b,hb⟩ := hp
  apply (Ideal.finiteSet_small_iff _).mpr
  exact (finite_lt_nat b).subset fun x hx => lt_of_not_ge fun h => hx (hb x h)

theorem slopeIdeal.small {T : Set (Point δ × ℕ)} (he : Function.Injective e) :
    (slopeIdeal e r D).Small T ↔ ∃ b, ∀ x ≥ b, ∀ y ≥ D x, r (e x) y ∉ T := by
  constructor
  · intro h
    obtain ⟨b,hb⟩ := ladder_test_tail
      (show ((Ideal.finiteSet ℕ).pushforward e).Eventually
        (fun j => ∀ y ≥ D (Function.invFun e j), r j y ∉ T) from h)
    exact ⟨b,fun x hx => by simpa only [Function.leftInverse_invFun he x] using hb x hx⟩
  rintro ⟨b,hb⟩
  apply slope_tail (P := fun j => ∀ y ≥ D (Function.invFun e j), r j y ∉ T)
  exact ⟨b,fun x hx => by simpa only [Function.leftInverse_invFun he x] using hb x hx⟩

theorem slope_extension {X : Type u} {J K : Ideal X} {b : X → Cardinal.{u}}
    (hr : ∀ x, (b x).IsRegular) (hj : J.IsProper) (hk : K.IsProper) (hl : J.Le K)
    (ht : HasTrueCofinality (frame b J) (length τ)) :
    HasTrueCofinality (frame b K) (length τ) := by
  have hc := true_length_regular hr hj ht
  obtain ⟨f,hf,hco⟩ := (tcf_iff_strict_sequence hr hj hc).mp ht
  apply (tcf_iff_strict_sequence hr hk hc).mpr
  refine ⟨f,fun x y hxy => hl _ (hf hxy),fun g => ?_⟩
  obtain ⟨x,hx⟩ := hco g
  exact ⟨x,hl _ hx⟩

end InfinitaryCombinatorics.PCF

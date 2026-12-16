import InfinitaryCombinatorics.PCF.LowCutSweep

/-!
# The same source terminal for every sufficiently slow escape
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
  {v : ℕ → Point δ → Cardinal.{u}} {A : Point δ × ℕ → Cardinal.{u}}
  {B : Cardinal.{u} → Set (Point δ × ℕ)} {H g : Point δ → ℕ}

/-- The conclusion refers to the original profile entries, not to the
auxiliary progressive labels or to an independently found product. -/
def LowCutSweep (k : Point δ → Cardinal.{u}) (i : Point δ) (e : ℕ → Point δ)
    (v : ℕ → Point δ → Cardinal.{u}) (H : Point δ → ℕ) : Prop :=
  HeightDiverges ((Ideal.finiteSet ℕ).pushforward e) H ∧
    ∀ K : Ideal (Point δ), K.IsProper → ((Ideal.finiteSet ℕ).pushforward e).Le K →
      ∀ g, HeightDiverges K g → (K.Eventually fun j => g j ≤ H j) →
      (K.Eventually fun j => k (e (g j)) < v (g j) j) ∧
      HasTrueCofinality (frame (fun j => v (g j) j) K) (length (horizontalRow k 0 i))

theorem LowCutRows.sweep (w : LowCutRows k i R e v)
    (hu : ℵ₀ < δ) (hk : δ < k i) (hi : (k i).IsSingular)
    (hm : StrictMono k) (he : StrictMono e) (hl : ∀ m, e m < i)
    (hc : ∀ ρ < k i, ∃ m, ∀ n ≥ m, ρ < k (e n))
    (hp : pseudopower (omegaStep (k i)) = Order.succ (omegaStep (k i))) :
    ∃ H, LowCutSweep k i e v H := by
  obtain ⟨A,y⟩ := w.atlas hu hk hl
  obtain ⟨B,hB⟩ := jech_9_5 y.regular y.prog
  obtain ⟨H,hH,hco⟩ := ladder_screen_ceiling he.injective
    (w.pass y hB (fun r => hm (hl r)))
  obtain ⟨r,hr⟩ := y.accept hB (hu.trans hk).le hp
  refine ⟨H,hH,?_⟩
  intro K hj hf g hg hle
  have ht : K.Eventually fun j => LowCutPass k i e v A B (g j) j :=
    K.eventually_mono (K.eventually_and (hf _ hco) hle) fun _ h => h.1 _ h.2
  have htcf := (hB.readout_iff y.regular y.prog y.size hj (fun j => (j,g j))).mpr
    ⟨K.eventually_mono (K.eventually_and ht (hg r))
      (fun _ h => h.1.2.2.1 (hr _ h.2.le)),
      fun _ h => y.reject hB (hu.trans hk).le hi hc hg ht h⟩
  refine ⟨K.eventually_mono ht (fun _ h => h.2.1),?_⟩
  exact tcf_of_eventual_eq (fun j => y.regular (j,g j))
    (fun j => w.regular (g j) j) hj (true_length_regular (fun j => y.regular (j,g j)) hj htcf)
      (K.eventually_mono ht (fun _ h => h.1.symm)) htcf

end InfinitaryCombinatorics.PCF

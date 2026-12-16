import InfinitaryCombinatorics.PCF.FullReturnProducts

/-!
# Common fixed readings under every proper extension, with no disintegration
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
  {x : Point δ → ℕ → Point δ} {q : Point δ → Point δ}
  {v : Point δ → ℕ → Point δ → Cardinal.{u}} {H : Point δ → Point δ → ℕ}
  {h : Point δ → ℕ}
  {M : Point δ → ℕ}
  {g : Point δ → ℕ}
  {P : Ideal (Point δ × ℕ)}
  {y : ℕ → Point δ → Cardinal.{u}} {A : Point δ → ℕ}
  {V' : Ideal (Point δ × ℕ)}
  {Z : Point δ → ℕ → Point δ → Ordinal.{u}}
  {D : Point δ → Cardinal.{u}} {B : Point δ → ℕ → Cardinal.{u}}
  {R' : ℕ} {T : Set (Point δ)}
  {s : ∀ j, Point (D j) → Section (fun l => finStep (k l) (a+n+1))}
  {Y : Point τ → Section D}
  {F : Point τ → Section (fun l => finStep (k l) (a+n+1))}
  {α : Point τ} {z : Section D} {g' : Point δ → Ordinal.{u}} {r l : ℕ}
  {d' : ℕ → Cardinal.{u}} {L' : ℕ → Point δ → Cardinal.{u}}
  {J : Ideal (Point δ)}

theorem horizontalRow_extension (ha : ∀ j, ℵ₀ ≤ k j)
    (hJ : J.IsProper) (hK : K.IsProper) (he : J.Le K)
    (ht : HasTrueCofinality (frame (horizontalRow k n) J) (length τ)) :
    HasTrueCofinality (frame (horizontalRow k n) K) (length τ) := by
  have hr (j) : (horizontalRow k n j).IsRegular := rowArray_regular ha (j,n)
  have hv := true_length_regular hr hJ ht
  obtain ⟨u,hu,hc⟩ := (tcf_iff_strict_sequence hr hJ hv).mp ht
  refine (tcf_iff_strict_sequence hr hK hv).mpr ⟨u,fun _ _ h => he _ (hu h),fun y => ?_⟩
  obtain ⟨i,hi⟩ := hc y
  exact ⟨i,he _ hi⟩

/-- Even a law not presented as a Fubini sum has the same
flattened values. Its pushforward has the separately recorded
direct values; this uses the actual owner map. -/
theorem FullReturnProducts.extension (z : FullReturnProducts k e f x c d')
    (ha : ∀ j, ℵ₀ ≤ k j) (hq : SplitLaw ((Ideal.finiteSet ℕ).pushforward f)
      (innerCutLaw x) (range e) q)
    (hu : U.IsProper)
    (hl : (((Ideal.finiteSet ℕ).pushforward f).fubini (innerCutLaw x)).Le U) (n : ℕ) :
    HasTrueCofinality (frame (horizontalRow k n) U) (length (c n)) ∧
    HasTrueCofinality (frame (horizontalRow k n) (U.pushforward q)) (length (d' n)) := by
  have hp : ((Ideal.finiteSet ℕ).pushforward f).Le (U.pushforward q) := by
    rw [← hq.project]
    exact Ideal.pushforward_mono hl q
  exact ⟨horizontalRow_extension ha z.proper hu hl (z.flat n),
    horizontalRow_extension ha (Ideal.finiteSet_isProper.pushforward f)
      (hu.pushforward q) hp (z.direct n)⟩

end InfinitaryCombinatorics.PCF

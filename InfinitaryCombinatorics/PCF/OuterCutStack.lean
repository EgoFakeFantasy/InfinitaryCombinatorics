import InfinitaryCombinatorics.PCF.InnerCutStack

/-!
# The terminal and every late outer reading inside one original row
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
  {s : ∀ j, Point (D j) → Section (fun l => finStep (k l) (n+1))}
  {F : Section (fun l => finStep (k l) (n+1))}

/-- These are real interval scales in one original product. The
late horizontal values and the terminal use the same sequence of
inner cuts. -/
theorem OrderedCutAssembly.outer_intervals
    (w : OrderedCutAssembly k S i R e x Z H q s F)
    (p : FirstGapLadder k μ T i t d e c) (ha : ∀ j, ℵ₀ ≤ k j)
    (hj : K.IsProper) (he : ((Ideal.finiteSet ℕ).pushforward e).Le K) :
    IntervalScale (K.fubini (innerCutLaw x)) F
      (fun l => jointCutOrdinal Z H q (l,0)) (c 0) ∧
    ∀ r, IntervalScale (K.fubini (innerCutLaw x)) F
      (fun l => jointCutOrdinal Z H q (l,d+r+1)) (c (R+r+1)) := by
  let J := K.fubini (innerCutLaw x)
  let v := fun j r l => clipCut (fun u y => (Z j u y).cof) (H j) r l
  have hprop : J.IsProper := (w.data.split hj he).proper_flat
  have step (m : ℕ) (τ : Cardinal.{u})
      (hc : HasTrueCofinality (frame (cutSubstitute v H q (fun _ => m)) J) (length τ)) :
      IntervalScale J F (fun l => jointCutOrdinal Z H q (l,m)) τ := by
    have ht : (fun l => (jointCutOrdinal Z H q (l,m)).cof) =
        cutSubstitute v H q (fun _ => m) :=
      funext fun l => congrFun (jointCutOrdinal_cof Z H q) (l,m)
    have hr (l) : (jointCutOrdinal Z H q (l,m)).cof.IsRegular := by
      rw [show (jointCutOrdinal Z H q (l,m)).cof = _ from congrFun ht l]
      exact (w.data.normalized.bound (fun _ => m) l).1
    exact (intervalScale_iff hprop hr (J.eventually_mono (w.band he) fun _ h => h m)).mpr
      (ht.symm ▸ hc)
  obtain ⟨h₀,h₁⟩ := w.data.normalized.actual p ha hj he
  exact ⟨step 0 _ h₀,fun r => step (d+r+1) _ (h₁ r)⟩

end InfinitaryCombinatorics.PCF

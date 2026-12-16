import InfinitaryCombinatorics.PCF.NormalizedSweep

/-!
# A simultaneous assembly on the very same inner and outer ladders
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

theorem LowCutAssembly.normalized (z : LowCutAssembly k S i R e x v H q) :
    LowCutAssembly k S i R e x (fun j => clipCut (v j) (H j)) H q :=
  ⟨z.outer,z.cofinal,fun j hj => (z.layers j hj).normalized,z.addr,z.cells⟩

theorem cutProfile_clip (m : ℕ) (j : Point δ) :
    cutProfile (clipCut y A) A m j = cutProfile y A (min m (A j+1)) j := by
  cases m with
  | zero => simp [cutProfile,clipCut]
  | succ r =>
    have hm : min (r+1) (A j+1) = min r (A j)+1 := by omega
    rw [hm]
    rfl

theorem widthProfile_clip :
    widthProfile (fun j => clipCut (v j) (H j)) H q h =
      widthProfile v H q (fun l => min (h l) (H (q l) l + 1)) := by
  funext l
  exact cutProfile_clip _ _

end InfinitaryCombinatorics.PCF

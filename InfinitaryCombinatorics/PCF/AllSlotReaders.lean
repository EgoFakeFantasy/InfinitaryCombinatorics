import InfinitaryCombinatorics.PCF.ClipReadout

/-!
# Unrestricted height sections on arbitrary extensions with exact cut representatives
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

/-- Fix the representatives once, before choosing the outer ideal, the
extension and the height. There is no guard on the height. -/
theorem LowCutAssembly.all_slot_readers (z : LowCutAssembly k S i R e x v H q)
    (hr : CutRowData k μ G C) :
    ∃ y : Point δ → ℕ → Point δ → Cardinal.{u}, LowCutAssembly k S i R e x y H q ∧
    (∀ j ∈ range e, ∀ r, (innerCutLaw x j).Eventually fun l => v j r l = y j r l) ∧
    (∀ l r, y (q l) r l < k l) ∧
    ∀ K : Ideal (Point δ), K.IsProper → ((Ideal.finiteSet ℕ).pushforward e).Le K →
    ∀ U : Ideal (Point δ), U.IsProper → (K.fubini (innerCutLaw x)).Le U →
    (∀ M : Point δ → ℕ, U.Eventually fun l => ∀ r,
       k (x (q l) (M (q l))) < cutProfile (y (q l)) (H (q l)) r l) ∧
    ∀ h : Point δ → ℕ, ∀ τ : Cardinal.{u},
      HasTrueCofinality (frame (fun l => widthAssigned k R (q l,h l)) U) (length τ) ↔
      HasTrueCofinality (frame (widthProfile y H q h) U) (length τ) := by
  refine ⟨_,z.normalized,fun j hj r => (z.layers j hj).clip_eq r,
    fun l r => (z.layers _ (z.addr l)).clip_rows.low r l,?_⟩
  intro J hj he V hv hle
  constructor
  · intro M
    apply hle
    apply (J.fubini (innerCutLaw x)).eventually_mono (z.owner_floor hr.strict he M)
    intro l hl r
    rw [cutProfile_clip]
    exact hl _ (min_le_right _ _)
  intro g ν
  rw [widthProfile_clip]
  exact (z.clip_iff hr he hv hle g).trans
    (z.proper_capped_iff hr hj he hv hle (V.eventually_of_forall fun _ => min_le_right _ _))

end InfinitaryCombinatorics.PCF

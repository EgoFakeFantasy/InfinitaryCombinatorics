import InfinitaryCombinatorics.PCF.CutProfileValue

/-!
# A prescribed cut and its one cofinality profile persist under every proper extension
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

open OrdinalProduct
variable {I X : Type u} {J : Ideal I} {D : I → Ideal X} {E : Set I} {π : X → I}
  {a : I → Cardinal.{u}} {b : X → Cardinal.{u}}
  {s : ∀ i, Point (a i) → Section b} {τ ν χ : Cardinal.{u}}
  {f : Point τ → Section a} {α : Point τ} {z : Section a} {g : X → Ordinal.{u}}
  {L : Ideal X} {p : Point τ → Section b} {ρ : Cardinal.{u}}

/-- One law, one point and one ordinal endpoint are chosen first.
Even on an extension the tested cut is on the very same sequence. -/
def PersistentCut (L : Ideal X) {b : X → Cardinal.{u}} {τ : Cardinal.{u}}
    (p : Point τ → Section b) (α : Point τ) (g : X → Ordinal.{u})
    (ν : Cardinal.{u}) : Prop :=
  ∀ V : Ideal X, V.IsProper → L.Le V → ScaleCut V p α g ∧
    HasTrueCofinality (frame (endpointCofs g) V) (length ν)

theorem ScaleCut.persistent (h : ScaleCut L p α g) (hs : RowScale L p)
    (hv : ν.IsRegular) (hz : Order.cof (Iio α) = ν)
    (ha : L.Eventually fun x => ℵ₀ ≤ (g x).cof) :
    PersistentCut L p α g ν := by
  obtain ⟨q,hq,_,_⟩ := h.subsequence hs hv hz
  obtain ⟨y⟩ := point_nonempty hv
  letI : Nonempty (Iio α) := ⟨q y⟩
  intro V hV hle
  have ht : ScaleCut V p α g := ExactUpper.mono h hle
  have hd : ScaleCut V p α (cutValue g) :=
    ExactUpper.congr ht (hle _ (L.eventually_mono ha fun x hx =>
      show g x = cutValue g x from (if_pos hx).symm))
  have h' : RowScale V p := by
    refine ⟨fun _ _ t => hle _ (hs.inc t),fun v => ?_⟩
    obtain ⟨u,hu⟩ := hs.cofinal v
    exact ⟨u,hle _ hu⟩
  obtain ⟨r,hr,_,hex⟩ := hd.subsequence h' hv hz
  have hi : OrdinalProduct.Increasing V (fun x => ordinalRows p (r x).val) :=
    fun _ _ t => h'.ord_inc (hr t)
  exact ⟨ht,hex.tcf hV hv hi (fun x => (endpointCofs_regular g x).aleph0_le)⟩

end InfinitaryCombinatorics.PCF

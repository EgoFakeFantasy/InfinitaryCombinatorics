import InfinitaryCombinatorics.PCF.DiagonalHeightTrace

/-!
# Increasing true height traces force eventually injective finite rows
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
theorem height_separation {a' : ULift.{u} ℕ → Cardinal.{u}}
    (hr : ∀ m, (a m).IsRegular) (hr' : ∀ m, (a' m).IsRegular)
    (ha : SpectralTrace a (heightFr Y) ν ν)
    (hb : SpectralTrace a' (heightFr Y) γ γ) (hne : ν ≠ γ) :
    ∃ d, ∀ m ≥ d, m ∈ Y → a ⟨m⟩ ≠ a' ⟨m⟩ := by
  classical
  by_contra hn
  push Not at hn
  let W := {m ∈ Y | a ⟨m⟩ = a' ⟨m⟩}
  have hw : IsCofinal W := by
    intro n
    obtain ⟨m,hm,hY,he⟩ := hn n
    exact ⟨m,⟨hY,he⟩,hm⟩
  obtain ⟨L,hL,hl⟩ := exists_ultrafilterDual_ideal_extending _ (heightFr_proper.{u} hw)
  have hy : (heightFr Y).Le L :=
    fun _ h' => hl _ (heightFr_le_of_tail ⟨0,fun _ _ h => h.1⟩ _ h')
  obtain ⟨ρ,hρ,hv⟩ := ultra_tcf_indexed hr hL
  have he : L.Eventually fun m => a m = a' m := hl _ ⟨0,fun _ _ h h' => h' h.2⟩
  have hv' := tcf_of_eventual_eq hr hr' hL.1 hρ he hv
  exact hne ((HeightHit.eq_of_trace ⟨L,hL,hy,hv⟩ ha).symm.trans
    (HeightHit.eq_of_trace ⟨L,hL,hy,hv'⟩ hb))

theorem height_trace_injective (hr : ∀ j n, (s j n).IsRegular)
    (hm : StrictMono q)
    (h : ∀ n, SpectralTrace (s (x n)) (heightFr Y) (q n) (q n)) (N : ℕ) :
    ∃ d, ∀ m ≥ d, m ∈ Y → Function.Injective (fun p : Fin N => s (x p.val) ⟨m⟩) := by
  classical
  choose! e he using fun p r : Fin N => fun hne : p ≠ r =>
    height_separation (hr (x p.val)) (hr (x r.val)) (h p.val) (h r.val)
      (fun heq => hne (Fin.ext (hm.injective heq)))
  obtain ⟨d,hd⟩ := (Set.finite_range fun z : Fin N × Fin N => e z.1 z.2).bddAbove
  refine ⟨d,?_⟩
  intro m hm' hy p r heq
  exact Classical.byContradiction fun hne => he p r hne m ((hd ⟨(p,r),rfl⟩).trans hm') hy heq

end InfinitaryCombinatorics.PCF

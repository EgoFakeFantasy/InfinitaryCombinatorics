import InfinitaryCombinatorics.PCF.PeakReadoutLimits

/-!
# A genuine common law for every decreasing sequence of supports
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k b : Point δ → Cardinal.{u}}
  {i j : Point δ} {E Q T S A C D H : Set (Point δ)} {U : Ideal (Point δ)}
  {V : Point δ → Ideal (Point δ)} {G : Cardinal.{u} → Set (Point δ × ℕ)}
  {g : Point δ → Point δ}
  {n m r d : ℕ} {p : ℕ → ℕ} {P : ℕ → Set (Point δ)}
  {x : ℕ → Point δ} {L : Ideal (ULift.{u} ℕ)} {Z : Set ℕ}
  {W : Ideal (Point δ × ℕ)} {y : Point δ × ℕ} {X : Set (Point δ)}
  {z : Point δ → ℕ → Point δ × ℕ}
  {l t : Point δ} {a : ℕ → Point δ} {r' : Point δ × ℕ}
  {I : Type u} {K : Ideal I} {e : I → Point δ} {d' : I → ℕ}
  {R : Set (Point δ × ℕ)}
  {J : Ideal I}
/-- The laws giving the value on successive supports may be unrelated.
A single law sees them all by taking a free height limit. -/
theorem JechSystem.readout_compact {A : Type u} {a : A → Cardinal.{u}}
    {B : Cardinal.{u} → Set A} (h : JechSystem a B)
    (hr : ∀ t, (a t).IsRegular) (hp : ∀ t, #A < a t) (hi : ∀ t, #I < a t)
    (r : I → A) {F : ℕ → Set I} (hf : Antitone F) :
    (∀ n, OnSupport (a ∘ r) (F n) τ) ↔
      ∃ K : Ideal I, K.IsUltrafilterDual ∧ (∀ n, K.Eventually (F n)) ∧
        HasTrueCofinality (frame (a ∘ r) K) (length τ) := by
  constructor
  · intro ht
    choose V hv hn hv' using ht
    have hc : IsCofinal (univ : Set ℕ) := fun n => ⟨n,mem_univ _,le_rfl⟩
    obtain ⟨L,hL,hl⟩ := exists_ultrafilterDual_ideal_extending _ (heightFr_proper.{u} hc)
    let D (n : ULift.{u} ℕ) := V n.down
    refine ⟨L.fubini D,hL.fubini D (fun n => hv n.down),?_,
      h.readout_fubini hr hp hi hL.1 (fun n => (hv n.down).1) r (fun n => hv' n.down)⟩
    intro n
    refine (Ideal.fubini_eventually_iff _ _ _).mpr
      (L.eventually_mono ((freeHeights_of_extends hL hl).tail n) ?_)
    exact fun m hm => (V m.down).eventually_mono
      (((hv m.down).small_or_compl_small _).resolve_left (hn m.down)) fun _ he => hf hm he
  rintro ⟨K,hK,he,ht⟩ n
  exact ⟨K,hK,fun hs => (hK.small_iff_not_eventually _).mp hs (he n),ht⟩

end InfinitaryCombinatorics.PCF

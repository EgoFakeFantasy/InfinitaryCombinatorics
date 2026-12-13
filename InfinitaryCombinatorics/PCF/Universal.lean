import InfinitaryCombinatorics.PCF.LocalScale
import InfinitaryCombinatorics.PCF.ClubGuess

/-! Universally cofinal sequences. The matrix argument is adapted from
Abraham and Magidor, Cardinal Arithmetic, Theorem 4.2. The simultaneous
bound on the bad columns only needs to hold modulo the threshold ideal. -/
namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {I : Type u} {a : I → Cardinal.{u}} {θ : Cardinal.{u}}

def Universal (a : I → Cardinal.{u}) (θ : Cardinal.{u}) (d : Point θ → Section a) :=
  ∀ U : Ideal I, U.IsUltrafilterDual → HasTrueCofinality (frame a U) (length θ) →
    (frame a U).IsCofinalFamily d

variable (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i)
include hr hp

theorem universal_family (hθ : θ.IsRegular) (hs : Order.succ #I < θ) :
    ∃ d, Universal a θ d := by
  classical
  by_contra hn
  have fail (d : Point θ → Section a) : ∃ U : Ideal I, U.IsUltrafilterDual ∧
      HasTrueCofinality (frame a U) (length θ) ∧
      ∃ g, ∀ α, (frame a U).eventuallyPointwiseLt (d α) g := by
    have h : ¬ Universal a θ d := fun h => hn ⟨d, h⟩
    unfold Universal ReducedProductFrame.IsCofinalFamily at h
    push Not at h
    obtain ⟨U, hu, ht, g, hg⟩ := h
    exact ⟨U, hu, ht, g, fun α => ultra_strict hu (hg α)⟩
  choose U hu ht g hg using fail
  let s (d) := Classical.choice (ht d).hasScaleWitness
  let X := Point (Order.succ #I)
  let Col := Point θ → Section a
  -- Each row rises pointwise above both earlier columns and their
  -- counterexample scales. No cardinal-valued type is used for recursion.
  have step (x : X) (prev : ∀ y, y < x → Col) :
      ∃ d : Col, ∀ y : Iio x, ∀ α i, prev y.val y.property α i < d α i ∧
        d α i > (s (prev y.val y.property)).seq α i := by
    have small := Order.lt_succ_iff.mp (initial_small x)
    let r (y : Iio x) := prev y.val y.property
    let f (α : Point θ) (y : Iio x) : Section a :=
      fun i => max (r y α i) ((s (r y)).seq α i)
    choose d hd using fun α => section_bound hr (fun i => small.trans_lt (hp i)) (f α)
    exact ⟨d, fun y α i => max_lt_iff.mp (hd α y i)⟩
  let c : X → Col := wellFounded_lt.fix fun x prev => (step x prev).choose
  have grow (x y : X) (h : x < y) (α : Point θ) (i : I) :
      c x α i < c y α i ∧ c y α i > (s (c x)).seq α i := by
    have he : c y = (step y (fun z _ => c z)).choose := WellFounded.fix_eq _ _ _
    rw [he]
    exact (step y (fun z _ => c z)).choose_spec ⟨x,h⟩ α i
  have small : #X < θ := (mk_ord_toType _).trans_lt hs
  obtain ⟨z, hz⟩ := progressive_directed hr hp θ X small (fun x => g (c x))
  change Section a at z
  choose t ht' using fun x => (s (c x)).cofinal z
  obtain ⟨β, hb⟩ := strict_bound hθ small t
  have hit (x : X) : ∃ i, c x β i < z i ∧ z i ≤ (s (c x)).seq β i := by
    have hle := positive_threshold a (hu (c x)) (ht (c x)) le_rfl
    have lo := (frame a (U (c x))).eventuallyPointwiseLt_trans (hg (c x) β)
      (z := z) (hle _ (hz x))
    have hi := (frame a (U (c x))).eventuallyLe_trans (ht' x)
      ((s (c x)).eventuallyLe_of_lt (hb x))
    by_contra! h
    exact (hu (c x)).isProper.not_eventually_of_forall_not
      (fun i w => (h i (lt_of_not_ge w.1.2)).not_ge w.2) ((U (c x)).eventually_and lo hi)
  choose p hlo hhi using hit
  have ne (x y : X) (h : x < y) : p x ≠ p y := by
    intro he
    have h' := hhi x
    rw [he] at h'
    exact (hlo y).not_ge (h'.trans (grow x y h β (p y)).2.le)
  have hin : Function.Injective p := fun x y he =>
    le_antisymm (le_of_not_gt fun h' => ne y x h' he.symm)
      (le_of_not_gt fun h' => ne x y h' he)
  exact (Order.lt_succ #I).not_ge ((mk_ord_toType _).symm.trans_le (mk_le_of_injective hin))

theorem universal_sequence (h : Possible a θ) :
    ∃ d : Point θ → Section a, Universal a θ d ∧
      ∀ ⦃x y⦄, x < y → (frame a (belowIdeal a θ)).eventuallyPointwiseLt (d x) (d y) := by
  obtain ⟨i, hi⟩ := h.lower hr
  have hg := (hp i).trans_le hi
  have ex : ∃ d, Universal a θ d := by
    rcases (Order.succ_le_of_lt hg).eq_or_lt with he | hs
    · obtain ⟨d⟩ := diagonal_support hr h.1 hg (belowIdeal a θ)
      refine ⟨d.seq, fun U hu ht => ?_⟩
      have hn : ¬ U.Small {j | a j = θ} := by
        intro hsmall
        obtain ⟨s⟩ := ht.hasScaleWitness
        obtain ⟨g, hg'⟩ := bound_off_fiber hr hp he (mk_length_level θ) hsmall s.seq
        exact not_cofinal_of_bound hu s.cofinal (g := g) hg'
      exact (d.withLargerIdeal U (localize_le (positive_threshold a hu ht le_rfl)
        ((hu.small_or_compl_small _).resolve_left hn))).cofinal
    · exact universal_family hr hp h.1 hs
  obtain ⟨d, hd⟩ := ex
  obtain ⟨s⟩ := pointwiseStrictDominatingSequence_of_directedBelow h.1
    (progressive_directed hr hp θ) d
  refine ⟨s.seq, fun U hu ht g => ?_, fun {_ _} hxy => s.increasing hxy⟩
  obtain ⟨α, hα⟩ := hd U hu ht g
  exact ⟨α, (frame a U).eventuallyLe_trans hα
    (U.eventually_mono (positive_threshold a hu ht le_rfl _ (s.dominates α)) fun _ hi => hi.1)⟩

end InfinitaryCombinatorics.PCF

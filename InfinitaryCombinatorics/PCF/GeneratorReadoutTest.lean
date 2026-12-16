import InfinitaryCombinatorics.PCF.PeakUniformTrace

/-!
# Exact tests for a true cofinality on the original proper ideal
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
/-- No regularity premise needs to be added to the readout contract.
Use the minimality part of true cofinality, not just a scale witness. -/
theorem true_length_regular {a : I → Cardinal.{u}} (hr : ∀ i, (a i).IsRegular)
    (hK : K.IsProper) (h : HasTrueCofinality (frame a K) (length τ)) :
    τ.IsRegular := by
  obtain ⟨s⟩ := h.hasScaleWitness
  constructor
  · by_contra! hn
    have hl : ∀ i, #(Point τ) < a i := fun i => by
      simpa only [Point,mk_ord_toType] using hn.trans_le (hr i).aleph0_le
    let d : Point τ → Section a := s.seq
    obtain ⟨y,hy⟩ := section_bound hr hl d
    obtain ⟨j,hj⟩ := s.cofinal y
    exact hK.not_eventually_of_forall_not (P := fun i => y i ≤ d j i)
      (fun i => (hy j i).not_ge) hj
  obtain ⟨S,hS,hs⟩ := Order.exists_cof_eq (Point τ)
  have hc : (frame a K).IsCofinalFamily (fun i : S => s.seq i.val) := by
    intro y
    obtain ⟨x,hx⟩ := s.cofinal y
    obtain ⟨j,hj,hxj⟩ := hS x
    refine ⟨⟨j,hj⟩,?_⟩
    rcases hxj.eq_or_lt with h'|h'
    · exact h' ▸ hx
    exact (frame a K).eventuallyLe_trans hx (s.eventuallyLe_of_lt h')
  have hb := h.cardinal_le_of_cofinalFamily _ hc
  simpa only [length,Point,mk_ord_toType,hs,Ordinal.cof_toType] using hb

/-- A single family of named generators tests any readout on its
original index set. The low conditions are individual smallness,
not smallness of their union. -/
theorem JechSystem.readout_iff {A : Type u} {a : A → Cardinal.{u}}
    {B : Cardinal.{u} → Set A} (h : JechSystem a B)
    (hr : ∀ t, (a t).IsRegular) (hp : ∀ t, #A < a t)
    (hi : ∀ t, #I < a t) (hK : K.IsProper) (r : I → A) :
    HasTrueCofinality (frame (a ∘ r) K) (length τ) ↔
      (K.Eventually fun l => r l ∈ B τ) ∧
      ∀ ν < τ, K.Eventually fun l => r l ∉ B ν := by
  refine ⟨?_,fun he => h.sandwich_readout hr hp hi hK r he.1 he.2⟩
  intro ht
  have hreg := true_length_regular (fun l => hr (r l)) hK ht
  refine ⟨((h.generates τ).comap r hr (fun l => hi (r l))).eventually_of_tcf
    (fun l => hr (r l)) (fun l => hi (r l)) hreg ht,?_⟩
  intro ν hv
  have hl := below_le_of_tcf (fun l => hr (r l)) hreg ht
  have hs := ((h.generates ν).comap r hr (fun l => hi (r l))).small
  exact K.subset_small (hl _ (below_mono _ (Order.succ_le_of_lt hv) _ hs))
    (fun _ hn => not_not.mp hn)

end InfinitaryCombinatorics.PCF

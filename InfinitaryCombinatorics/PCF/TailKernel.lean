import InfinitaryCombinatorics.PCF.ForwardPrune

/-!
# The actual cut, its kernel, and the forward terminal spectrum

Start with an actual least illegal label on the trace C and one
realizing tail law. The kernel X is a large subset of C below
the cut. Every possible value in its tail image is still realized
on X. This also keeps the original μ-bound.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k a : Point δ → Cardinal.{u}}
  {i q : Point δ} {C X T Y : Set (Point δ)} {U : Ideal (Point δ)}
  {B : Cardinal.{u} → Set (Point δ)}

structure TailKernel (a : Point δ → Cardinal.{u}) (C X : Set (Point δ))
    (i : Point δ) (U : Ideal (Point δ)) (τ : Cardinal.{u})
    (B : Cardinal.{u} → Set (Point δ)) : Prop where
  regular : ∀ j, (a j).IsRegular
  prog : ∀ j, #(Point δ) < a j
  system : JechSystem a B
  law : CutLaw C i U
  value : HasTrueCofinality (frame a U) (length τ)
  newLabel : τ ∉ range a
  least : ∀ ρ < τ, OnSupport a C ρ → ρ ∈ range a
  inside : X ⊆ C ∩ Iio i
  large : U.Eventually X
  top : X ⊆ B τ

theorem CutLaw.kernel (h : CutLaw C i U) (hr : ∀ j, (a j).IsRegular)
    (hp : ∀ j, #(Point δ) < a j) (ht : HasTrueCofinality (frame a U) (length τ))
    (hn : τ ∉ range a) (hl : ∀ ρ < τ, OnSupport a C ρ → ρ ∈ range a) :
    ∃ B X, TailKernel a C X i U τ B := by
  obtain ⟨B,hB⟩ := jech_9_5 hr hp
  have hb := (h.ultra.small_or_compl_small (B τ)).resolve_left
    (ultra_generator hr hp (hB.generates τ) h.ultra ht)
  exact ⟨B,(C ∩ Iio i) ∩ B τ,hr,hp,hB,h,ht,hn,hl,
    inter_subset_left,U.eventually_and h.sites hb,inter_subset_right⟩

theorem TailKernel.sub_top (h : TailKernel a C X i U τ B) :
    tailImage a X i ⊆ B τ := by
  intro j hj
  rw [← h.system.closed τ]
  exact AtTail.onSupport (show AtTail a X i (a j) from hj) |>.mono h.top

theorem TailKernel.status (h : TailKernel a C X i U τ B)
    (hν : AtTail a X i ν) :
    ν ≤ τ ∧ (ν < τ → ν ∈ range a) := by
  have ht := hν.onSupport
  exact ⟨Order.lt_succ_iff.mp ((below_iff_onSupport h.regular).mp
    (h.system.generates τ).small _ (ht.mono h.top)),
    fun hv => h.least ν hv (ht.mono (h.inside.trans inter_subset_left))⟩

theorem TailKernel.strict (h : TailKernel a C X i U τ B)
    {j} (hj : j ∈ tailImage a X i) : a j < τ :=
  lt_of_le_of_ne (h.status hj).1 (fun he => h.newLabel ⟨j,he⟩)


end InfinitaryCombinatorics.PCF

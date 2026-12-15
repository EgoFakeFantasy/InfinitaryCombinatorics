import InfinitaryCombinatorics.PCF.NestedReceivers

/-!
# A dominant missing value on a whole prefix

The comparison is with *all* terminal laws on an ambient prefix,
including bounded pieces. The law realizing the maximum is an
original tail law on the smaller club.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i : Point δ} {C E T : Set (Point δ)} {U : Ideal (Point δ)}
  {B : Cardinal.{u} → Set (Point δ × ℕ)} {d e : ℕ} {D : Set (Point δ)}
  {P : ℕ → Set (Point δ)} {r : ℕ → ℕ}

  {f : ℕ → ℕ} {l : Point δ} {A R : Set (Point δ)}

def PrefixTop (k : Point δ → Cardinal.{u}) (E : Set (Point δ))
    (i : Point δ) (τ : Cardinal.{u}) : Prop :=
  OnSupport (horizontalRow k 0) (E ∩ Iio i) τ ∧
    ∀ ν, OnSupport (horizontalRow k 0) (E ∩ Iio i) ν → ν ≤ τ

theorem PrefixTop.unique (h : PrefixTop k E i τ) (h' : PrefixTop k E i ν) :
    τ = ν := le_antisymm (h'.2 _ h.1) (h.2 _ h'.1)

theorem CutLaw.prefix_top (h : CutLaw E i U)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hB : JechSystem (rowArray k) B)
    (ht : HasTrueCofinality (frame (horizontalRow k 0) U) (length τ))
    (hc : ∀ l ∈ E, l < i → (l,0) ∈ B τ) : PrefixTop k E i τ := by
  refine ⟨h.on_prefix ht,?_⟩
  rintro ν ⟨V,hv,hs,hν⟩
  exact terminal_le_of_mem hk hp hB hv hν
    (V.eventually_mono ((hv.small_or_compl_small _).resolve_left hs)
      fun j hj => hc j hj.1 hj.2)

theorem ReceiverData.top_jump (h : ReceiverData k μ C D B P r f)
    (hm : μ.IsSingular) (hu : ℵ₀ < δ) (hk : ∀ j, δ < k j) (hb : ∀ j, k j < μ)
    (hg : StrictMono k) (hc : ContinuousBelow k)
    (hC : C ⊆ E) (hi : i ∈ D) (hx : i ∈ StrictLimitPoints (P 0))
    (hU : CutLaw D i U) (ht : TerminalDefect k μ U τ) (hmax : PrefixTop k E i τ) :
    omegaStep (omegaStep (k i)) < τ := by
  obtain ⟨V,hv,ρ,hlo,hρ⟩ := (h.levels.level 0).at_limit hm hu hk hb hg hc h.system
    (h.limits i hi) hx
  have hle := hmax.2 ρ ((hv.enlarge ((h.levels.below 0).trans hC)).on_prefix hρ)
  have hgt := lt_of_le_of_ne (hlo.trans hle) (fun he => ht.missing ⟨i,he⟩)
  obtain ⟨d,hd⟩ := (h.linked hm hu hk hb hg hc hi hU ht.value).1 hgt
  obtain ⟨W,hw,σ,hσ,hvσ⟩ := (hd d le_rfl).realized
  exact hσ.trans_le (hmax.2 σ ((hw.enlarge ((h.levels.below _).trans hC)).on_prefix hvσ))


end InfinitaryCombinatorics.PCF

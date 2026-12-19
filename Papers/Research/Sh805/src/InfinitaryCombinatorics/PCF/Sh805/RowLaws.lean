import InfinitaryCombinatorics.PCF.OmegaRowBound

/-!
# The original array and the cut law

Use the same index set for the terminal slot and the positive finite rows.
The law at a cut sees its initial segment and every final segment there.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

section BoundedRowLabels

variable {δ μ τ ρ : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {E : Set (Point δ)}

/-- The terminal row is indexed by zero here, as in rowArray. -/
noncomputable def horizontalRow (k : Point δ → Cardinal.{u}) (n : ℕ) (i : Point δ) :=
  rowArray k (i,n)

theorem base_lt_horizontalRow (k : Point δ → Cardinal.{u}) (n : ℕ) (i : Point δ) :
    k i < horizontalRow k n i := by
  cases n with
  | zero => exact (lt_omegaStep _).trans (Order.lt_succ _)
  | succ n => exact lt_finStep_succ _ n

end BoundedRowLabels

section GeneratorLaw

variable {A X : Type u} {a : A → Cardinal.{u}} {B : Cardinal.{u} → Set A}
  {D : Ideal X} {V : X → Ideal A} {τ : Cardinal.{u}}

theorem JechSystem.tcf_le_of_mem {U : Ideal A} {ν : Cardinal.{u}}
    (hB : JechSystem a B)
    (hu : U.IsUltrafilterDual) (ht : HasTrueCofinality (frame a U) (length τ))
    (he : U.Eventually (· ∈ B ν)) : τ ≤ ν := by
  apply Order.lt_succ_iff.mp
  apply (cofBelow_iff _ ht _).mp
  exact (hB.generates ν).small _ hu
    (fun hs => hu.not_small_and_compl_small _ ⟨hs,he⟩)

end GeneratorLaw

section HeightCone

variable {I A : Type u} {a : A → Cardinal.{u}} {B : Cardinal.{u} → Set A}
  {κ θ τ : Cardinal.{u}} {U : Ideal I} {P : (I → ℕ) → Prop}
  {r : I → ℕ → A} {T : Set A}

/-- Evaluate a graph without changing the law on the sites. -/
def heightLaw (U : Ideal I) (r : I → ℕ → A) (g : I → ℕ) : Ideal A :=
  U.pushforward fun i => r i (g i)

end HeightCone

section GraphReadout

variable {I J A : Type u} {a : A → Cardinal.{u}} {B : Cardinal.{u} → Set A}
  {T : Set I} {W : Ideal (I × ℕ)} {R : Set (I × ℕ)}
  {Z : J → Set (I × ℕ)}
  {P : (I → ℕ) → Prop}

theorem readout_tcf_iff {U : Ideal I} (r : I → A)
    (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i)
    (hu : U.IsUltrafilterDual) (ν : Cardinal.{u}) :
    HasTrueCofinality (frame a (U.pushforward r)) (length ν) ↔
      HasTrueCofinality (frame (a ∘ r) U) (length ν) := by
  obtain ⟨τ,hτ,ht⟩ := ultra_tcf_indexed (fun i => hr (r i)) hu
  have he := tcf_pushforward_of_small_fibres r (fun _ => rfl) hr
    (fun i => (mk_subtype_le (fun j => r j = i)).trans_lt (hp i)) hu.1 hτ ht
  exact ⟨fun h => unique_tcf _ he h ▸ ht,fun h => unique_tcf _ ht h ▸ he⟩

end GraphReadout

section RawHeightSwitch

variable {I : Type u} {k : I → Cardinal.{u}} {μ τ : Cardinal.{u}}
  {B : Cardinal.{u} → Set (I × ℕ)} {U : Ideal I} {E : Set I}

theorem raw_height_iff (hk : ∀ i, ℵ₀ ≤ k i) (hp : ∀ i, #I < k i)
    (hu : U.IsUltrafilterDual) (g : I → ℕ) (ν : Cardinal.{u}) :
    HasTrueCofinality
      (frame (rowArray k) (heightLaw U (fun i n => (i,n+1)) g)) (length ν) ↔
    HasTrueCofinality (frame (fun i => finStep (k i) (g i+1)) U) (length ν) := by
  have ha (x) : #I < rowArray k x := by
    rcases x with ⟨i,_|n⟩
    · exact (hp i).trans ((lt_omegaStep _).trans (Order.lt_succ _))
    exact (hp i).trans (lt_finStep_succ _ n)
  exact readout_tcf_iff (fun i => (i,g i+1)) (rowArray_regular hk) ha hu ν

end RawHeightSwitch

section AdjacentEnvelope

variable {I : Type u} {U : Ideal I}
  {k : I → Cardinal.{u}} {B : Cardinal.{u} → Set (I × ℕ)} {h : I → ℕ}
  {ν ρ : Cardinal.{u}}

/-- The positive finite successor at the indicated height. -/
noncomputable def pairedRow (k : I → Cardinal.{u}) (g : I → ℕ) (i : I) :=
  finStep (k i) (g i + 1)

theorem pairedRow_generator (hk : ∀ i, ℵ₀ ≤ k i) (hp : ∀ i, #I < k i)
    (hB : JechSystem (rowArray k) B) (hu : U.IsUltrafilterDual)
    (ht : HasTrueCofinality (frame (pairedRow k h) U) (length ν)) :
    U.Eventually fun i => (i,h i+1) ∈ B ν := by
  have h' := ultra_generator (rowArray_regular hk) (rowArray_progressive hk hp)
    (hB.generates _) (hu.pushforward (fun i => (i,h i+1)))
    ((raw_height_iff hk hp hu h ν).mpr ht)
  exact (hu.small_or_compl_small _).resolve_left h'

theorem pairedRow_le_of_generator (hk : ∀ i, ℵ₀ ≤ k i) (hp : ∀ i, #I < k i)
    (hB : JechSystem (rowArray k) B) (hu : U.IsUltrafilterDual)
    (ht : HasTrueCofinality (frame (pairedRow k h) U) (length ν))
    (hm : U.Eventually fun i => (i,h i+1) ∈ B ρ) : ν ≤ ρ :=
  hB.tcf_le_of_mem (hu.pushforward (fun i => (i,h i+1)))
    ((raw_height_iff hk hp hu h ν).mpr ht) hm

end AdjacentEnvelope

section TerminalCutLaw

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i : Point δ} {C X : Set (Point δ)} {U : Ideal (Point δ)}

/-- A legal tail law at i, concentrated on the prescribed sites. -/
structure CutLaw (C : Set (Point δ)) (i : Point δ) (U : Ideal (Point δ)) : Prop where
  ultra : U.IsUltrafilterDual
  sites : U.Eventually (· ∈ (C ∩ Iio i : Set (Point δ)))
  finalSeg : ∀ j < i, U.Eventually fun t => j < t

theorem CutLaw.lower (h : CutLaw C i U) (hc : ContinuousBelow k)
    (hg : StrictMono k) (hi : Order.IsSuccLimit i) (hs : (k i).IsSingular)
    {a : Point δ → Cardinal.{u}} (hr : ∀ j, (a j).IsRegular) (hb : ∀ j, k j < a j)
    (ht : HasTrueCofinality (frame a U) (length ν)) : k i < ν := by
  obtain ⟨ρ,hρ,hρ'⟩ := ultra_tcf_indexed hr h.ultra
  have hv : ν.IsRegular := unique_tcf _ hρ' ht ▸ hρ
  refine lt_of_le_of_ne (le_of_not_gt ?_) (fun heq => hs.2 (heq.symm ▸ hv).cof_ord)
  intro hn
  obtain ⟨j,hj,hk⟩ := hc i hi _ hn
  have ha : OnSupport a {t | j < t} ν :=
    ⟨U,h.ultra,fun hh => (h.ultra.small_iff_not_eventually _).mp hh (h.finalSeg _ hj),ht⟩
  obtain ⟨t,ht',hle⟩ := ha.lower hr
  exact hle.not_gt (hk.trans ((hg ht').trans (hb t)))

end TerminalCutLaw

section CutWindow

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i : Point δ} {C X : Set (Point δ)} {U : Ideal (Point δ)}

/-- Small means bounded on X below i. Retain the ambient coordinates. -/
def cutWindow (X : Set (Point δ)) (i : Point δ) (hi : ∃ t, t < i) : Ideal (Point δ) where
  Small P := ∃ t < i, ∀ j ∈ X, t < j → ¬ P j
  empty_small := ⟨hi.choose,hi.choose_spec,fun _ _ _ h => h⟩
  subset_small := by
    rintro _ _ ⟨t,ht,h⟩ hs
    exact ⟨t,ht,fun j hj hl hm => h j hj hl (hs _ hm)⟩
  union_small := by
    rintro _ _ ⟨t,ht,h⟩ ⟨s,hs,h'⟩
    refine ⟨max t s,max_lt ht hs,?_⟩
    rintro j hj hm (ha|hb)
    · exact h j hj ((le_max_left _ _).trans_lt hm) ha
    exact h' j hj ((le_max_right _ _).trans_lt hm) hb

theorem cutWindow.law {hi : ∃ t, t < i} (hu : U.IsUltrafilterDual)
    (hl : (cutWindow X i hi).Le U) (hX : X ⊆ C ∩ Iio i) :
    CutLaw C i U ∧ U.Eventually (· ∈ X) := by
  have hx : U.Eventually (· ∈ X) :=
    hl _ ⟨hi.choose,hi.choose_spec,fun _ hj _ hn => hn hj⟩
  exact ⟨⟨hu,U.eventually_mono hx (fun _ hj => hX hj),fun j hj =>
    hl _ ⟨j,hj,fun _ _ ht hn => hn ht⟩⟩,hx⟩

end CutWindow

section StableTerminal

variable {δ μ τ ν : Cardinal.{u}} {k a : Point δ → Cardinal.{u}}
  {i q : Point δ} {C X T Y : Set (Point δ)} {U : Ideal (Point δ)}
  {B : Cardinal.{u} → Set (Point δ)}

theorem strict_cut_proper (h : q ∈ StrictLimitPoints Y) :
    (cutWindow Y q h.1).IsProper := by
  rintro ⟨t,ht,hh⟩
  obtain ⟨j,hj,hjt,_⟩ := h.2 t ht
  exact hh _ hj hjt trivial

theorem CutLaw.accumulates (h : CutLaw C i U)
    (hi : ∃ j, j < i) (he : U.Eventually (· ∈ Y)) :
    i ∈ StrictLimitPoints Y := by
  refine ⟨hi,?_⟩
  intro t ht
  by_contra hn
  apply h.ultra.1.not_eventually_false
  exact U.eventually_mono (U.eventually_and (U.eventually_and he h.sites)
    (h.finalSeg t ht)) fun j hj => hn ⟨j,hj.1.1,hj.2,hj.1.2.2⟩

end StableTerminal

end InfinitaryCombinatorics.PCF

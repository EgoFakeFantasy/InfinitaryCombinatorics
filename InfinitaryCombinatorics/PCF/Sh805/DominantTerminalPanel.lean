import InfinitaryCombinatorics.PCF.Sh805.ClubDefectSquare

/-!
# Choose all inner laws before any finite block

The original law U need not concentrate on any single level.
Only almost all inner laws need an anchor; the default law at
the remaining sites is the original law itself.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i j ε : Point δ} {C E T : Set (Point δ)} {U : Ideal (Point δ)}
  {B : Cardinal.{u} → Set (Point δ × ℕ)} {d m n w : ℕ}
  {S : ℕ → Set (Point δ)} {p q : ℕ → ℕ} {A R D X : Set (Point δ)} {γ : Cardinal.{u}}

  {P : ℕ → Set (Point δ)} {r f : ℕ → ℕ} {V : Point δ → Ideal (Point δ)}
  {b : Point δ → Cardinal.{u}} {g : Point δ → Point δ} {l : Point δ}

structure TerminalPanel (k : Point δ → Cardinal.{u}) (μ : Cardinal.{u})
    (B : Cardinal.{u} → Set (Point δ × ℕ)) (R : Set (Point δ))
    (i : Point δ) (U : Ideal (Point δ)) (V : Point δ → Ideal (Point δ))
    (b : Point δ → Cardinal.{u}) : Prop where
  law : ∀ j, CutLaw R i (V j)
  value : ∀ j, HasTrueCofinality (frame (horizontalRow k 0) (V j)) (length (b j))
  anchored : U.Eventually fun j => ∃ C ⊆ R, ∃ d, TracePlateau k μ B C d ∧
    CutLaw C i (V j) ∧ RowAnchor μ B j (V j)

theorem TerraceReflection.panel (h : TerraceReflection k μ B R T)
    (hk : ∀ j, ℵ₀ ≤ k j) (hi : i ∈ T) (hsub : T ⊆ R) (hU : CutLaw T i U) :
    ∃ V b, TerminalPanel k μ B R i U V b := by
  classical
  have aux (j : Point δ) : ∃ W, CutLaw R i W ∧
      (j ∈ T ∩ Iio i → ∃ C ⊆ R, ∃ d, TracePlateau k μ B C d ∧
        CutLaw C i W ∧ RowAnchor μ B j W) := by
    by_cases hj : j ∈ T ∩ Iio i
    · obtain ⟨Y,hy,d,hd,W,hW,ha⟩ := h _ hi _ hj.1 hj.2
      exact ⟨W,hW.enlarge hy,fun _ => ⟨Y,hy,d,hd,hW,ha⟩⟩
    exact ⟨U,hU.enlarge hsub,fun hy => (hj hy).elim⟩
  choose W hW ha using aux
  choose c _ hv using fun j => ultra_tcf_indexed (a := horizontalRow k 0)
    (fun t => rowArray_regular hk (t,0)) (hW j).ultra
  exact ⟨W,c,hW,hv,U.eventually_mono hU.sites ha⟩

theorem TerminalPanel.join (h : TerminalPanel k μ B R i U V b)
    (hu : U.IsUltrafilterDual) : CutLaw R i (U.fubini V) := by
  refine ⟨hu.fubini V (fun j => (h.law j).ultra),?_,?_⟩
  · exact (Ideal.fubini_eventually_iff U V _).mpr (U.eventually_of_forall fun j => (h.law j).sites)
  intro t ht
  exact (Ideal.fubini_eventually_iff U V _).mpr
    (U.eventually_of_forall fun j => (h.law j).finalSeg _ ht)

end InfinitaryCombinatorics.PCF

/-!
# A reflected Fubini sum cannot lower a capped terminal value

The upper bound uses the *same* wider prefix. For the reverse
bound, membership in a terminal generator reflects back at
almost all sites. Neither law can be replaced independently.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i j ε : Point δ} {C E T : Set (Point δ)} {U : Ideal (Point δ)}
  {B : Cardinal.{u} → Set (Point δ × ℕ)} {d m n w : ℕ}
  {S : ℕ → Set (Point δ)} {p q : ℕ → ℕ} {A R D X : Set (Point δ)} {γ : Cardinal.{u}}

  {P : ℕ → Set (Point δ)} {r f : ℕ → ℕ} {V : Point δ → Ideal (Point δ)}
  {b : Point δ → Cardinal.{u}} {g : Point δ → Point δ} {l : Point δ}

theorem TerminalPanel.reflect (h : TerminalPanel k μ B R i U V b)
    (hk : ∀ j, ℵ₀ ≤ k j)
    (hw : ∀ j, pseudopower (omegaStep (k j)) = Order.succ (omegaStep (k j)))
    (hB : JechSystem (rowArray k) B) (hγ : γ < μ)
    (he : (U.fubini V).Eventually fun t => (t,0) ∈ B γ) :
    U.Eventually fun j => (j,0) ∈ B γ := by
  have ht := (Ideal.fubini_eventually_iff U V _).mp he
  apply U.eventually_mono (U.eventually_and h.anchored ht)
  rintro j ⟨⟨_,_,_,hd,hV,ha⟩,hj⟩
  exact ha.terminal hk hw hB hd hV hγ hj

theorem TerminalPanel.flatten (h : TerminalPanel k μ B R i U V b)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hw : ∀ j, pseudopower (omegaStep (k j)) = Order.succ (omegaStep (k j)))
    (hB : JechSystem (rowArray k) B) (hu : U.IsUltrafilterDual)
    (ht : TerminalDefect k μ U τ) (hr : R ⊆ E)
    (htop : PrefixTop k E i τ) :
    HasTrueCofinality (frame (horizontalRow k 0) (U.fubini V)) (length τ) := by
  have hl := h.join hu
  obtain ⟨ρ,_,hρ⟩ := ultra_tcf_indexed (a := horizontalRow k 0)
    (fun j => rowArray_regular hk (j,0)) hl.ultra
  have hle := htop.2 _ ((hl.enlarge hr).on_prefix hρ)
  have hge := terminal_le_of_mem hk hp hB hu ht.value
    (h.reflect hk hw hB (hle.trans_lt ht.below)
      (terminal_generator_large hk hp hB hl.ultra hρ))
  exact le_antisymm hle hge ▸ hρ

theorem TerminalPanel.regular (h : TerminalPanel k μ B R i U V b)
    (hk : ∀ j, ℵ₀ ≤ k j) (j : Point δ) : (b j).IsRegular := by
  obtain ⟨ρ,hρ,ht⟩ := ultra_tcf_indexed (a := horizontalRow k 0)
    (fun t => rowArray_regular hk (t,0)) (h.law j).ultra
  exact unique_tcf _ ht (h.value j) ▸ hρ

end InfinitaryCombinatorics.PCF

/-!
# The same outer law reads exactly the same missing value

The upper bound is the true prefix maximum. A smaller inner
label is necessarily named, by uniqueness of this maximum.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i j ε : Point δ} {C E T : Set (Point δ)} {U : Ideal (Point δ)}
  {B : Cardinal.{u} → Set (Point δ × ℕ)} {d m n w : ℕ}
  {S : ℕ → Set (Point δ)} {p q : ℕ → ℕ} {A R D X : Set (Point δ)} {γ : Cardinal.{u}}

  {P : ℕ → Set (Point δ)} {r f : ℕ → ℕ} {V : Point δ → Ideal (Point δ)}
  {b : Point δ → Cardinal.{u}} {g : Point δ → Point δ} {l : Point δ}

theorem TerminalPanel.profile (h : TerminalPanel k μ B R i U V b)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hw : ∀ j, pseudopower (omegaStep (k j)) = Order.succ (omegaStep (k j)))
    (hB : JechSystem (rowArray k) B) (hu : U.IsUltrafilterDual)
    (ht : TerminalDefect k μ U τ) (hr : R ⊆ E)
    (htop : PrefixTop k E i τ) :
    HasTrueCofinality (frame b U) (length τ) := by
  obtain ⟨ρ,_,hρ⟩ := ultra_tcf_indexed (h.regular hk) hu
  have hf := fubini_tcf (a := horizontalRow k 0)
    (fun x => rowArray_regular hk (x,0)) (fun x => (hp x).trans (base_lt_horizontalRow k 0 x))
    V (fun x => (h.law x).ultra) h.value hu hρ
  exact unique_tcf _ hf (h.flatten hk hp hw hB hu ht hr htop) ▸ hρ

theorem TerminalPanel.bound (h : TerminalPanel k μ B R i U V b)
    (hr : R ⊆ E) (htop : PrefixTop k E i τ) (j : Point δ) : b j ≤ τ :=
  htop.2 _ (((h.law j).enlarge hr).on_prefix (h.value j))

theorem TerminalPanel.named (h : TerminalPanel k μ B R i U V b)
    (hd : DominantTrace k μ B E R) (htop : PrefixTop k E i τ)
    (ht : τ < μ) (hj : b j < τ) : b j ∈ range (horizontalRow k 0) := by
  by_contra hn
  have hy : TerminalDefect k μ (V j) (b j) := ⟨hj.trans ht,hn,h.value j⟩
  exact hj.ne ((hd _ _ _ (h.law j) hy).2.1.unique htop)

end InfinitaryCombinatorics.PCF

/-!
# Uniformly chosen inner laws for all block tests

The quantifier order is one panel V, then each block m, then
almost all j and all sufficiently large n. No countable
intersection is taken in U.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i j ε : Point δ} {C E T : Set (Point δ)} {U : Ideal (Point δ)}
  {B : Cardinal.{u} → Set (Point δ × ℕ)} {d m n w : ℕ}
  {S : ℕ → Set (Point δ)} {p q : ℕ → ℕ} {A R D X : Set (Point δ)} {γ : Cardinal.{u}}

  {P : ℕ → Set (Point δ)} {r f : ℕ → ℕ} {V : Point δ → Ideal (Point δ)}
  {b : Point δ → Cardinal.{u}} {g : Point δ → Point δ} {l : Point δ}

theorem TerminalPanel.screen (h : TerminalPanel k μ B R i U V b)
    (hu : ℵ₀ < δ) (hk : ∀ j, δ < k j) (hc : ContinuousBelow k) (hg : StrictMono k)
    (hw : ∀ j, pseudopower (omegaStep (k j)) = Order.succ (omegaStep (k j)))
    (hB : JechSystem (rowArray k) B) (hU : CutLaw T i U)
    (ht : TerminalDefect k μ U τ) (m : ℕ) :
    U.Eventually fun j => ScreenedRows k i τ (b j) m (V j) := by
  have h0 (t) := (hu.trans (hk t)).le
  have hp (t) := (mk_ord_toType δ).trans_lt (hk t)
  have hlim := isSuccLimit_of_mem_strictLimitPoints_univ
    (strictLimitPoints_mono (subset_univ _) hU.strict_limit)
  have hs := hc.singular hg hlim hu (hk i)
  obtain ⟨ρ,hρ,hv⟩ := ultra_tcf_indexed (a := horizontalRow k 0)
    (fun t => rowArray_regular h0 (t,0)) hU.ultra
  have hτ : τ.IsRegular := unique_tcf _ hv ht.value ▸ hρ
  have hf := raw_height_trap h0 hp hw hB hU.ultra ht.value
  have he := hf.pure_iterate_exit (h0 i) h0 hw hτ ht.missing m
  apply U.eventually_mono (U.eventually_and h.anchored he)
  rintro j ⟨⟨Y,_,_,hl,hV,ha⟩,hj⟩
  obtain ⟨σ,hσ⟩ := ha.screened_rows h0 hp hc hg hs hB hl hV ht.below hj
  exact unique_tcf _ hσ.1 (h.value j) ▸ hσ

theorem BlockRowsBelow.strict {W : Ideal (Point δ)} (h : BlockRowsBelow k i τ m W)
    (ht : HasTrueCofinality (frame (horizontalRow k 0) W) (length ν)) :
    omegaStep^[m] (k i) < ν := by
  obtain ⟨_,_,hv,a,ha⟩ := h
  obtain ⟨t,ht',_,hle,_⟩ := ha a le_rfl
  exact (((ht'.trans_lt (lt_finStep_succ _ _)).trans_le hle).trans_eq
    (unique_tcf _ hv ht))

def PanelExits (k : Point δ → Cardinal.{u}) (U : Ideal (Point δ))
    (i : Point δ) (τ : Cardinal.{u}) (V : Point δ → Ideal (Point δ)) : Prop :=
  ∀ m : ℕ, U.Eventually fun j => BlockRowsBelow k i τ m (V j)

end InfinitaryCombinatorics.PCF

/-!
# Realize the profile on the original outer ultrafilter

In the nonconstant case the profile can be read in the
original terminal row, with one map defined before m.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i j ε : Point δ} {C E T : Set (Point δ)} {U : Ideal (Point δ)}
  {B : Cardinal.{u} → Set (Point δ × ℕ)} {d m n w : ℕ}
  {S : ℕ → Set (Point δ)} {p q : ℕ → ℕ} {A R D X : Set (Point δ)} {γ : Cardinal.{u}}

  {P : ℕ → Set (Point δ)} {r f : ℕ → ℕ} {V : Point δ → Ideal (Point δ)}
  {b : Point δ → Cardinal.{u}} {g : Point δ → Point δ} {l : Point δ}

structure ExactPanel (k : Point δ → Cardinal.{u}) (μ : Cardinal.{u})
    (B : Cardinal.{u} → Set (Point δ × ℕ)) (R : Set (Point δ))
    (i : Point δ) (U : Ideal (Point δ)) (τ : Cardinal.{u})
    (V : Point δ → Ideal (Point δ)) (b : Point δ → Cardinal.{u}) : Prop extends
    TerminalPanel k μ B R i U V b where
  profile_value : HasTrueCofinality (frame b U) (length τ)
  joint_value : HasTrueCofinality (frame (horizontalRow k 0) (U.fubini V)) (length τ)
  cap : ∀ j, b j ≤ τ
  named_below : ∀ j, b j < τ → b j ∈ range (horizontalRow k 0)
  exits : PanelExits k U i τ V

theorem TerminalPanel.exact_panel (h : TerminalPanel k μ B R i U V b)
    (hu : ℵ₀ < δ) (hk : ∀ j, δ < k j) (hc : ContinuousBelow k) (hg : StrictMono k)
    (hw : ∀ j, pseudopower (omegaStep (k j)) = Order.succ (omegaStep (k j)))
    (hB : JechSystem (rowArray k) B) (hU : CutLaw T i U)
    (ht : TerminalDefect k μ U τ) (hsub : T ⊆ R) (hr : R ⊆ E)
    (hd : DominantTrace k μ B E R) : ExactPanel k μ B R i U τ V b := by
  have h0 (t) := (hu.trans (hk t)).le
  have hp (t) := (mk_ord_toType δ).trans_lt (hk t)
  have htop := (hd _ _ _ (hU.enlarge hsub) ht).2.1
  exact ⟨h,h.profile h0 hp hw hB hU.ultra ht hr htop,h.flatten h0 hp hw hB hU.ultra ht hr htop,
    h.bound hr htop,fun _ => h.named hd htop ht.below,
    fun m => U.eventually_mono (h.screen hu hk hc hg hw hB hU ht m)
      (fun j hj => hj.below (h.bound hr htop j))⟩

theorem ExactPanel.selection (h : ExactPanel k μ B R i U τ V b)
    (hu : U.IsUltrafilterDual) :
    (U.Eventually fun j => b j = τ) ∨
      ∃ g : Point δ → Point δ, U.Eventually fun j =>
        b j = horizontalRow k 0 (g j) ∧ b j < τ := by
  classical
  rcases hu.eventually_or_eventually_not (fun j => b j = τ) with he|hn
  · exact Or.inl he
  have aux (j) : ∃ t, b j ≠ τ → b j = horizontalRow k 0 t := by
    by_cases hj : b j = τ
    · exact ⟨j,fun h' => (h' hj).elim⟩
    obtain ⟨t,ht⟩ := h.named_below _ (lt_of_le_of_ne (h.cap j) hj)
    exact ⟨t,fun _ => ht.symm⟩
  choose f hf using aux
  exact Or.inr ⟨f,U.eventually_mono hn fun j hj =>
    ⟨hf j hj,lt_of_le_of_ne (h.cap j) hj⟩⟩

end InfinitaryCombinatorics.PCF

/-!
# Push the very same law along named upper coordinates

A single map serves all finite block thresholds. The original
true cofinality survives pushforward, not just the upper bound.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i j ε : Point δ} {C E T : Set (Point δ)} {U : Ideal (Point δ)}
  {B : Cardinal.{u} → Set (Point δ × ℕ)} {d m n w : ℕ}
  {S : ℕ → Set (Point δ)} {p q : ℕ → ℕ} {A R D X : Set (Point δ)} {γ : Cardinal.{u}}

  {P : ℕ → Set (Point δ)} {r f : ℕ → ℕ} {V : Point δ → Ideal (Point δ)}
  {b : Point δ → Cardinal.{u}} {g : Point δ → Point δ} {l : Point δ}

theorem ExactPanel.push (h : ExactPanel k μ B R i U τ V b)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hu : U.IsUltrafilterDual) (ht : TerminalDefect k μ U τ)
    (he : U.Eventually fun j => b j = horizontalRow k 0 (g j) ∧ b j < τ) :
    HasTrueCofinality (frame (horizontalRow k 0) (U.pushforward g)) (length τ) := by
  have hr (j) : (horizontalRow k 0 j).IsRegular := rowArray_regular hk (j,0)
  obtain ⟨ρ,hρ,hv⟩ := ultra_tcf_indexed hr hu
  have hτ : τ.IsRegular := unique_tcf _ hv ht.value ▸ hρ
  exact (readout_tcf_iff g hr (fun t => (hp t).trans (base_lt_horizontalRow k 0 t)) hu τ).mpr
    (tcf_of_eventual_eq (h.regular hk) (fun j => hr (g j)) hu.1 hτ
      (U.eventually_mono he fun _ hj => hj.1) h.profile_value)

theorem ExactPanel.moves (h : ExactPanel k μ B R i U τ V b)
    (he : U.Eventually fun j => b j = horizontalRow k 0 (g j) ∧ b j < τ) (m : ℕ) :
    U.Eventually fun j => omegaStep^[m] (k i) < k (g j) := by
  apply U.eventually_mono (U.eventually_and he (h.exits (m+2)))
  intro j hj
  have hgt := (hj.2.strict (h.value j)).trans_eq hj.1.1
  rw [Function.iterate_succ_apply',Function.iterate_succ_apply'] at hgt
  have hm := Order.lt_succ_iff.mp
    (show omegaStep (omegaStep (omegaStep^[m] (k i))) < Order.succ (omegaStep (k (g j)))
      from hgt)
  exact lt_of_not_ge fun hle => (lt_omegaStep _).not_ge (hm.trans (omegaStep_monotone hle))

theorem ExactPanel.constant_rows (h : ExactPanel k μ B R i U τ V b)
    (he : U.Eventually fun j => b j = τ) (m : ℕ) :
    U.Eventually fun j =>
      HasTrueCofinality (frame (horizontalRow k 0) (V j)) (length τ) ∧
        BlockRowsBelow k i τ m (V j) :=
  U.eventually_mono (U.eventually_and he (h.exits m))
    fun j hj => ⟨hj.1 ▸ h.value j,hj.2⟩

end InfinitaryCombinatorics.PCF

/-!
# The first cut of a prescribed law, without changing it

Use the least bounded prefix carrying the ultrafilter itself.
Taking the earliest cut in the spectrum would allow a different
ultrafilter and would not give this conclusion.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i j ε : Point δ} {C E T : Set (Point δ)} {U : Ideal (Point δ)}
  {B : Cardinal.{u} → Set (Point δ × ℕ)} {d m n w : ℕ}
  {S : ℕ → Set (Point δ)} {p q : ℕ → ℕ} {A R D X : Set (Point δ)} {γ : Cardinal.{u}}

  {P : ℕ → Set (Point δ)} {r f : ℕ → ℕ} {V : Point δ → Ideal (Point δ)}
  {b : Point δ → Cardinal.{u}} {g : Point δ → Point δ} {l : Point δ}

theorem terminal_fixed_cut (hu : U.IsUltrafilterDual)
    (hk : ∀ j, ℵ₀ ≤ k j) (hg : StrictMono k) (he : ∀ ξ < μ, ∃ j, ξ < k j)
    (ht : TerminalDefect k μ U τ) (hlo : U.Eventually fun t => horizontalRow k 0 t < τ) :
    ∃ l, CutLaw univ l U := by
  let S := {l : Point δ | U.Eventually (· ∈ (Iic l : Set (Point δ)))}
  obtain ⟨t,ht'⟩ := he τ ht.below
  have hm : t ∈ S := by
    apply U.eventually_mono hlo
    intro j hj
    exact le_of_not_gt fun hgt =>
      (ht'.trans ((hg hgt).trans (base_lt_horizontalRow _ 0 _))).not_ge hj.le
  obtain ⟨x,hx,hmin⟩ := wellFounded_lt.has_min S ⟨t,hm⟩
  change U.Eventually (· ∈ (Iic x : Set (Point δ))) at hx
  have hne : U.Eventually fun j => j ≠ x := by
    apply (hu.eventually_or_eventually_not (fun j => j = x)).resolve_left
    intro heq
    have hU := (hu.pushforward_eq_excludePoint_iff_eventually_eq (fun j => j) x).mpr heq
    rw [Ideal.pushforward_id] at hU
    have hr (j) : (horizontalRow k 0 j).IsRegular := rowArray_regular hk (j,0)
    have hv := ht.value
    rw [hU] at hv
    exact ht.missing ⟨x,unique_tcf _ (principal_tcf _ hr x) hv⟩
  refine ⟨x,hu,U.eventually_mono (U.eventually_and hx hne)
    (fun _ hj => ⟨trivial,lt_of_le_of_ne hj.1 hj.2⟩),?_⟩
  intro j hj
  apply (hu.eventually_or_eventually_not (fun t => j < t)).resolve_right
  intro hn
  exact hmin j (show j ∈ S from U.eventually_mono hn fun _ h => le_of_not_gt h) hj

theorem CutLaw.strict_above (h : CutLaw C l U)
    (hg : StrictMono k) (he : U.Eventually fun t => ν < k t) : ν < k l := by
  by_contra hn
  exact h.ultra.1.not_eventually_false
    (U.eventually_mono (U.eventually_and h.sites he) fun t ht =>
      hn (ht.2.trans (hg ht.1.2)))

end InfinitaryCombinatorics.PCF

/-!
# A strictly later receiver for the same terminal defect

The projected cut need not lie in the input club. The named
coordinates come from genuine inner laws at the first cut and
escape every finite block measured from that cut.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i j ε : Point δ} {C E T : Set (Point δ)} {U : Ideal (Point δ)}
  {B : Cardinal.{u} → Set (Point δ × ℕ)} {d m n w : ℕ}
  {S : ℕ → Set (Point δ)} {p q : ℕ → ℕ} {A R D X : Set (Point δ)} {γ : Cardinal.{u}}

  {P : ℕ → Set (Point δ)} {r f : ℕ → ℕ} {V : Point δ → Ideal (Point δ)}
  {b : Point δ → Cardinal.{u}} {g : Point δ → Point δ} {l : Point δ}

structure NamedProjection (k : Point δ → Cardinal.{u}) (μ : Cardinal.{u})
    (i : Point δ) (U : Ideal (Point δ)) (τ : Cardinal.{u})
    (b : Point δ → Cardinal.{u}) (g : Point δ → Point δ) (l : Point δ) : Prop where
  names : U.Eventually fun j => b j = horizontalRow k 0 (g j) ∧ b j < τ
  moves : ∀ m : ℕ, U.Eventually fun j => omegaStep^[m] (k i) < k (g j)
  cut : CutLaw univ l (U.pushforward g)
  value : TerminalDefect k μ (U.pushforward g) τ
  later : i < l
  bounds : omegaSquareStep (k i) ≤ k l ∧ k l < τ

theorem ExactPanel.project (h : ExactPanel k μ B R i U τ V b)
    (hu : ℵ₀ < δ) (hk : ∀ j, δ < k j) (hc : ContinuousBelow k) (hg : StrictMono k)
    (he : ∀ ξ < μ, ∃ j, ξ < k j) (hU : U.IsUltrafilterDual)
    (ht : TerminalDefect k μ U τ)
    (hn : U.Eventually fun j => b j = horizontalRow k 0 (g j) ∧ b j < τ) :
    ∃ l, NamedProjection k μ i U τ b g l := by
  have h0 (t) := (hu.trans (hk t)).le
  have hp (t) := (mk_ord_toType δ).trans_lt (hk t)
  have ht' : TerminalDefect k μ (U.pushforward g) τ :=
    ⟨ht.below,ht.missing,h.push h0 hp hU ht hn⟩
  obtain ⟨x,hx⟩ := terminal_fixed_cut (hU.pushforward g) h0 hg he ht'
    (show U.Eventually (fun j => horizontalRow k 0 (g j) < τ) from
      U.eventually_mono hn fun _ hj => hj.1.symm.trans_lt hj.2)
  have hi := isSuccLimit_of_mem_strictLimitPoints_univ hx.strict_limit
  have hx' (m : ℕ) := hx.strict_above hg (ν := omegaStep^[m] (k i)) (h.moves hn m)
  exact ⟨x,hn,h.moves hn,hx,ht',hg.lt_iff_lt.mp (hx' 0),
    ciSup_le (fun n => (hx' n).le),
    hx.lower hc hg hi (hc.singular hg hi hu (hk x))
      (fun t => rowArray_regular h0 (t,0)) (base_lt_horizontalRow k 0) ht'.value⟩

end InfinitaryCombinatorics.PCF

/-!
# A panel of true terminal cofinalities at a dominant defect

The outer law, missing value, and panel are fixed before choosing
the block. Either almost all inner laws realize the very same
defect or a single pushforward realizes it further on. This
does not show that either alternative is impossible.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i j ε : Point δ} {C E T : Set (Point δ)} {U : Ideal (Point δ)}
  {B : Cardinal.{u} → Set (Point δ × ℕ)} {d m n w : ℕ}
  {S : ℕ → Set (Point δ)} {p q : ℕ → ℕ} {A R D X : Set (Point δ)} {γ : Cardinal.{u}}

  {P : ℕ → Set (Point δ)} {r f : ℕ → ℕ} {V : Point δ → Ideal (Point δ)}
  {b : Point δ → Cardinal.{u}} {g : Point δ → Point δ} {l : Point δ}

def PanelAt (k : Point δ → Cardinal.{u}) (μ : Cardinal.{u})
    (B : Cardinal.{u} → Set (Point δ × ℕ)) (R : Set (Point δ))
    (i : Point δ) (U : Ideal (Point δ)) (τ : Cardinal.{u}) : Prop :=
  ∃ V b, ExactPanel k μ B R i U τ V b ∧
    ((U.Eventually fun j => b j = τ) ∨ ∃ g l, NamedProjection k μ i U τ b g l)

theorem DominantTrace.panel_at (h : DominantTrace k μ B E R)
    (hu : ℵ₀ < δ) (hk : ∀ j, δ < k j) (hc : ContinuousBelow k) (hg : StrictMono k)
    (he : ∀ ξ < μ, ∃ j, ξ < k j)
    (hw : ∀ j, pseudopower (omegaStep (k j)) = Order.succ (omegaStep (k j)))
    (hB : JechSystem (rowArray k) B) (hRE : R ⊆ E) (hTR : T ⊆ R)
    (hT : IsClub T) (hr : TerraceReflection k μ B R T)
    (hU : CutLaw T i U) (ht : TerminalDefect k μ U τ) : PanelAt k μ B R i U τ := by
  have hi := strictLimitPoints_subset_of_dirSupClosed hT.dirSupClosed hU.strict_limit
  obtain ⟨W,c,hp⟩ := hr.panel (fun j => (hu.trans (hk j)).le) hi hTR hU
  have hx := hp.exact_panel hu hk hc hg hw hB hU ht hTR hRE h
  refine ⟨W,c,hx,?_⟩
  rcases hx.selection hU.ultra with hc'|⟨g,hg'⟩
  · exact Or.inl hc'
  exact Or.inr ⟨g,hx.project hu hk hc hg he hU.ultra ht hg'⟩

theorem ReceiverData.exact_panels (h : ReceiverData k μ C D B P r f)
    (hd : δ.IsRegular) (hu : ℵ₀ < δ) (hk : ∀ j, δ < k j)
    (hc : ContinuousBelow k) (hg : StrictMono k) (he : ∀ ξ < μ, ∃ j, ξ < k j)
    (hw : ∀ j, pseudopower (omegaStep (k j)) = Order.succ (omegaStep (k j)))
    (hdm : DominantTrace k μ B E R) (hRE : R ⊆ E) (hED : E ⊆ D) (hR : IsClub R) :
    ∃ T ⊆ R, IsClub T ∧ SharpDefects k μ B R T ∧ ∀ i U τ, CutLaw T i U →
      TerminalDefect k μ U τ → PanelAt k μ B R i U τ := by
  obtain ⟨Y,hy,hY,hr⟩ := h.reflect_subclub hd hu hk hg hc hw hR (hRE.trans hED)
  exact ⟨Y,hy,hY,hdm.sharp hu hk hc hg hw h.system hRE hy hY hr,
    fun _ _ _ hU ht => hdm.panel_at hu hk hc hg he hw h.system hRE hy hY hr hU ht⟩

end InfinitaryCombinatorics.PCF

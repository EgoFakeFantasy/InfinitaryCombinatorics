import InfinitaryCombinatorics.PCF.Sh805.RepeatedCutDichotomy

/-!
# Failure to retain the original reading requires uncountable actual width
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

universe u₀
variable {δ μ τ ν : Cardinal.{u}} {k b : Point δ → Cardinal.{u}}
  {i j t : Point δ} {E Q T X C : Set (Point δ)} {U : Ideal (Point δ)}
  {V : Point δ → Ideal (Point δ)} {G : Cardinal.{u} → Set (Point δ × ℕ)}
  {n m : ℕ} {e : ℕ → Point δ} {M : ℕ → Point δ → Prop} {v : ℕ → Point δ → ℕ}
  {β c : ℕ → Cardinal.{u}} {s : ℕ → ℕ} {L : Set ℕ} {J : Type u₀}

/-- The alternative values must be witnessed on ladders realizing
every other requested test and capped coordinate at the same time. -/
def stationLows (k : Point δ → Cardinal.{u}) (X : Set (Point δ)) (i : Point δ)
    (M : ℕ → Point δ → Prop) (v : ℕ → Point δ → ℕ)
    (β : ℕ → Cardinal.{u}) (n : ℕ) : Set Cardinal.{u} :=
  {ν | ν < β n ∧ ∃ e c, StationRowLadder k X i M v e c ∧ c ≤ β ∧ c n = ν}

theorem CutLaw.station_width (hU : CutLaw X i U) (h : CutRowData k μ G C)
    (hi : Order.cof (Iio i) = ℵ₀) (hM : ∀ n, U.Eventually (M n))
    (ht : ∀ n, HasTrueCofinality (frame (fun l => horizontalRow k (v n l) l) U)
      (length (β n))) (L : Set ℕ) :
    (∃ e c, StationRowLadder k X i M v e c ∧ c ≤ β ∧ ∀ n ∈ L, c n = β n) ∨
      ∃ n ∈ L, ¬ (stationLows k X i M v β n).Countable := by
  classical
  by_cases hx : ∀ n ∈ L, (stationLows k X i M v β n).Countable
  · let B (n : ℕ) := {ν | n ∈ L ∧ ν ∈ stationLows k X i M v β n}
    have hc (n : ℕ) : (B n).Countable := by
      by_cases hn : n ∈ L
      · exact (hx _ hn).mono fun _ hp => hp.2
      exact countable_empty.mono fun _ hp => (hn hp.1).elim
    obtain ⟨e,c,p,hle,ha⟩ := hU.station_cap h hi hM ht (B := B) hc (fun _ _ hz => hz.2.1)
    exact Or.inl ⟨e,c,p,hle,fun n hn => (hle n).eq_or_lt.resolve_right fun hl =>
      ha n ⟨hn,hl,e,c,p,hle,rfl⟩⟩
  push Not at hx
  exact Or.inr hx

end InfinitaryCombinatorics.PCF

/-!
# Exactness or genuinely many fixed-row alternatives in a scheduled family
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

universe u₀
variable {δ μ τ ν : Cardinal.{u}} {k b : Point δ → Cardinal.{u}}
  {i j t : Point δ} {E Q T X C : Set (Point δ)} {U : Ideal (Point δ)}
  {V : Point δ → Ideal (Point δ)} {G : Cardinal.{u} → Set (Point δ × ℕ)}
  {n m : ℕ} {e : ℕ → Point δ} {M : ℕ → Point δ → Prop} {v : ℕ → Point δ → ℕ}
  {β c : ℕ → Cardinal.{u}} {s : ℕ → ℕ} {L : Set ℕ} {J : Type u₀}

def StationAgreement (k : Point δ → Cardinal.{u}) (μ : Cardinal.{u}) (X : Set (Point δ))
    (i : Point δ) (M : ℕ → Point δ → Prop) (v : ℕ → Point δ → ℕ)
    (β : ℕ → Cardinal.{u}) (s : ℕ → ℕ) : Prop :=
  ∃ e c, StationRowLadder k X i M v e c ∧ c ≤ β ∧
    ∀ m, β (s m) < μ → c (s m) = β (s m)

/-- Include the fixed rows via the slots s. Other products may be
arbitrary mixtures on the same sites. -/
theorem CutLaw.station_rows (hU : CutLaw X i U) (h : CutRowData k μ G C)
    (hi : Order.cof (Iio i) = ℵ₀) (hM : ∀ n, U.Eventually (M n))
    (ht : ∀ n, HasTrueCofinality (frame (fun l => horizontalRow k (v n l) l) U)
      (length (β n))) (s : ℕ → ℕ) :
    StationAgreement k μ X i M v β s ∨
      ∃ m, β (s m) < μ ∧ ¬ (stationLows k X i M v β (s m)).Countable := by
  rcases hU.station_width h hi hM ht (s '' {m | β (s m) < μ}) with
    ⟨e,c,p,hc,he⟩ | ⟨_,⟨m,hm,rfl⟩,hu⟩
  · exact Or.inl ⟨e,c,p,hc,fun m hm => he _ ⟨m,hm,rfl⟩⟩
  exact Or.inr ⟨m,hm,hu⟩

def stationAddresses (k : Point δ → Cardinal.{u}) (X : Set (Point δ)) (i : Point δ)
    (M : ℕ → Point δ → Prop) (v : ℕ → Point δ → ℕ)
    (β : ℕ → Cardinal.{u}) (s : ℕ → ℕ) (m : ℕ) : Set (Point δ) :=
  {t | i < t ∧ omegaStep (k i) ≤ k t ∧ horizontalRow k 0 i < horizontalRow k m t ∧
    horizontalRow k m t ∈ stationLows k X i M v β (s m)}

end InfinitaryCombinatorics.PCF

/-!
# Legal addresses for lower terminal and positive row readings
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

universe u₀
variable {δ μ τ ν : Cardinal.{u}} {k b : Point δ → Cardinal.{u}}
  {i j t : Point δ} {E Q T X C : Set (Point δ)} {U : Ideal (Point δ)}
  {V : Point δ → Ideal (Point δ)} {G : Cardinal.{u} → Set (Point δ × ℕ)}
  {n m : ℕ} {e : ℕ → Point δ} {M : ℕ → Point δ → Prop} {v : ℕ → Point δ → ℕ}
  {β c : ℕ → Cardinal.{u}} {s : ℕ → ℕ} {L : Set ℕ} {J : Type u₀}

theorem RecurrentPrefixTower.lower_address (q : RecurrentPrefixTower k μ G E Q T V b)
    (h : CutRowData k μ G C) (hd : DominantTrace k μ G E Q)
    (hi : i ∈ T) (hc : Q ⊆ C) (hx : X ⊆ Q)
    (hs : ∀ l, v (s m) l = m) (hβ : β (s 0) = b i) (hb : β (s m) < μ)
    (hv : ν ∈ stationLows k X i M v β (s m)) :
    ν ∈ range (fun n => horizontalRow k n i) ∨
      ν ∈ horizontalRow k m '' stationAddresses k X i M v β s m := by
  have hex := hv
  obtain ⟨hl,e,c,p,_,rfl⟩ := hv
  obtain ⟨W,hw,hv⟩ := p.read hs
  have hμ := hl.trans hb
  have hlim := isSuccLimit_of_mem_strictLimitPoints_univ
    (strictLimitPoints_mono (subset_univ _) hw.strict_limit)
  have hsing := h.continuous.singular h.strict hlim h.uncountable (h.large i)
  have hgt := hw.lower h.continuous h.strict hlim hsing
    (fun l => rowArray_regular h.aleph (l,m)) (base_lt_horizontalRow k m) hv
  have hr : c (s m) ∈ range (horizontalRow k m) := by
    cases m with
    | zero =>
      by_contra hn
      have ht := (hd i W _ (hw.enlarge hx) ⟨hμ,hn,hv⟩).2.1
      exact hl.ne (ht.unique (q.maximum i hi) |>.trans hβ.symm)
    | succ m =>
      exact h.rows m _ hμ ⟨W,hw.ultra,fun hy =>
        (hw.ultra.small_iff_not_eventually _).mp hy
          (W.eventually_mono hw.sites fun _ hz => hc (hx hz.1)),hv⟩
  obtain ⟨t,ht⟩ := hr
  rcases le_or_gt (c (s m)) (horizontalRow k 0 i) with hlo|hhi
  · obtain ⟨n,hn⟩ := h.middle_row
      (true_length_regular (fun j => rowArray_regular h.aleph (j,m)) hw.ultra.1 hv) hgt hlo
    exact Or.inl ⟨n,hn.symm⟩
  have hle : omegaStep (k i) ≤ k t := by
    apply le_of_not_gt
    intro hn
    have hh := omegaStep_singular (h.aleph i)
    apply hhi.not_ge
    rw [← ht]
    cases m with
    | zero => exact Order.succ_le_succ (omegaStep_le hn hh)
    | succ n => exact ((finStep_lt hn hh (n+1)).trans (Order.lt_succ _)).le
  exact Or.inr ⟨t,⟨h.strict.lt_iff_lt.mp ((lt_omegaStep _).trans_le hle),hle,
    by rw [ht]; exact hhi,ht.symm ▸ hex⟩,ht⟩

end InfinitaryCombinatorics.PCF

/-!
# Genuine uncountable width above the entire local successor block
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

universe u₀
variable {δ μ τ ν : Cardinal.{u}} {k b : Point δ → Cardinal.{u}}
  {i j t : Point δ} {E Q T X C : Set (Point δ)} {U : Ideal (Point δ)}
  {V : Point δ → Ideal (Point δ)} {G : Cardinal.{u} → Set (Point δ × ℕ)}
  {n m : ℕ} {e : ℕ → Point δ} {M : ℕ → Point δ → Prop} {v : ℕ → Point δ → ℕ}
  {β c : ℕ → Cardinal.{u}} {s : ℕ → ℕ} {L : Set ℕ} {J : Type u₀}

/-- If a low row cannot be retained under joint thinning, its many
alternative readings occur at actual, strictly shifted, original
addresses. No membership of those addresses in the good club is used. -/
theorem RecurrentPrefixTower.ladder_width (q : RecurrentPrefixTower k μ G E Q T V b)
    (h : CutRowData k μ G C) (hd : DominantTrace k μ G E Q)
    (hi : i ∈ T) (hc : Q ⊆ C) (hx : X ⊆ Q)
    (hs : ∀ m l, v (s m) l = m) (hβ : β (s 0) = b i)
    (hU : CutLaw X i U) (hw : Order.cof (Iio i) = ℵ₀)
    (hM : ∀ n, U.Eventually (M n))
    (ht : ∀ n, HasTrueCofinality (frame (fun l => horizontalRow k (v n l) l) U)
      (length (β n))) :
    StationAgreement k μ X i M v β s ∨
      ∃ m, β (s m) < μ ∧
        ¬ (horizontalRow k m '' stationAddresses k X i M v β s m).Countable := by
  rcases hU.station_rows h hw hM ht s with hp | ⟨m,hm,hn⟩
  · exact Or.inl hp
  refine Or.inr ⟨m,hm,fun hh => hn (((countable_range (fun n => horizontalRow k n i)).union hh).mono ?_)⟩
  exact fun _ hv => q.lower_address h hd hi hc hx (hs m) hβ hm hv

theorem stationAddresses.bounded (hg : StrictMono k) (hb : β (s m) ≤ k t) :
    stationAddresses k X i M v β s m ⊆ Iio t := by
  intro j hj
  by_contra hn
  have he : t ≤ j := le_of_not_gt hn
  exact ((base_lt_horizontalRow k m j).trans hj.2.2.2.1).not_ge
    (hb.trans (hg.monotone he))

end InfinitaryCombinatorics.PCF

/-!
# All actual low fixed-row readings on one ladder at every countable tower cut
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

universe u₀
variable {δ μ τ ν : Cardinal.{u}} {k b : Point δ → Cardinal.{u}}
  {i j t : Point δ} {E Q T X C : Set (Point δ)} {U : Ideal (Point δ)}
  {V : Point δ → Ideal (Point δ)} {G : Cardinal.{u} → Set (Point δ × ℕ)}
  {n m : ℕ} {e : ℕ → Point δ} {M : ℕ → Point δ → Prop} {v : ℕ → Point δ → ℕ}
  {β c : ℕ → Cardinal.{u}} {s : ℕ → ℕ} {L : Set ℕ} {J : Type u₀}

/-- In particular at ambient length ω₁, keep every low fixed-row
reading, not just a globally minimal missing one. All additional mixed
products get true values, not necessarily their original values. -/
theorem RecurrentPrefixTower.omega_one_ladder (q : RecurrentPrefixTower k μ G E Q T V b)
    (h : CutRowData k μ G C) (hd : DominantTrace k μ G E Q)
    (hi : i ∈ T) (hc : Q ⊆ C) (hx : X ⊆ Q)
    (hs : ∀ m l, v (s m) l = m) (hβ : β (s 0) = b i)
    (hU : CutLaw X i U) (hw : Order.cof (Iio i) = ℵ₀)
    (hM : ∀ n, U.Eventually (M n))
    (ht : ∀ n, HasTrueCofinality (frame (fun l => horizontalRow k (v n l) l) U)
      (length (β n))) (hδ : δ = Order.succ ℵ₀) (he : ∀ ξ < μ, ∃ t, ξ < k t) :
    StationAgreement k μ X i M v β s := by
  apply (q.ladder_width h hd hi hc hx hs hβ hU hw hM ht).resolve_right
  rintro ⟨m,hm,hn⟩
  obtain ⟨t,ht⟩ := he _ hm
  have htc : (Iio t).Countable := le_aleph0_iff_set_countable.mp
    (Order.le_of_lt_succ ((initial_small t).trans_eq hδ))
  exact hn ((htc.mono (stationAddresses.bounded h.strict ht.le)).image _)

/-- The terminal is among the retained readings, even when other
coordinates of β are not below μ. -/
theorem StationAgreement.terminal (p : StationAgreement k μ X i M v β s)
    (hs : ∀ l, v (s 0) l = 0) (hb : β (s 0) < μ) :
    ∃ e c, StationRowLadder k X i M v e c ∧
      HasTrueCofinality (frame (horizontalRow k 0) ((Ideal.finiteSet ℕ).pushforward e))
        (length (β (s 0))) := by
  obtain ⟨e,c,p,_,he⟩ := p
  have ha : (fun l => horizontalRow k (v (s 0) l) l) = horizontalRow k 0 := by
    funext l
    rw [hs]
  have ht := p.actual (s 0)
  rw [ha,he _ hb] at ht
  exact ⟨e,c,p,ht⟩

end InfinitaryCombinatorics.PCF

/-!
# Pin down the particular terminal reading or obtain uncountably many below it
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

universe u₀
variable {δ μ τ ν : Cardinal.{u}} {k b : Point δ → Cardinal.{u}}
  {i j t : Point δ} {E Q T X C : Set (Point δ)} {U : Ideal (Point δ)}
  {V : Point δ → Ideal (Point δ)} {G : Cardinal.{u} → Set (Point δ × ℕ)}
  {n m : ℕ} {e : ℕ → Point δ} {M : ℕ → Point δ → Prop} {v : ℕ → Point δ → ℕ}
  {β c : ℕ → Cardinal.{u}} {s : ℕ → ℕ} {L : Set ℕ} {J : Type u₀}

/-- Failure of exactness for just the terminal gives real width
inside this one address gap, not merely width in some other row. -/
theorem RecurrentPrefixTower.exact_or_gap_width
    (q : RecurrentPrefixTower k μ G E Q T V b)
    (h : CutRowData k μ G C) (hd : DominantTrace k μ G E Q)
    (hi : i ∈ T) (hc : Q ⊆ C) (hx : X ⊆ Q)
    (hs : ∀ l, v 0 l = 0) (hβ : β 0 = b i)
    (hU : CutLaw X i U) (hw : Order.cof (Iio i) = ℵ₀)
    (hM : ∀ n, U.Eventually (M n))
    (ht : ∀ n, HasTrueCofinality (frame (fun l => horizontalRow k (v n l) l) U)
      (length (β n))) :
    (∃ e c, StationRowLadder k X i M v e c ∧ c ≤ β ∧ c 0 = b i) ∨
      (¬ (horizontalRow k 0 '' stationAddresses k X i M v β id 0).Countable) ∧
        ∀ t ∈ T, i < t → stationAddresses k X i M v β id 0 ⊆ Iio t := by
  rcases hU.station_width h hw hM ht {0} with he | ⟨n,hn,hu⟩
  · obtain ⟨e,c,p,hc',hv⟩ := he
    exact Or.inl ⟨e,c,p,hc',(hv 0 rfl).trans hβ⟩
  have hn' : n = 0 := hn
  subst n
  have hb : β 0 < μ := hβ.trans_lt (q.table.active i (q.active hi)).below
  refine Or.inr ⟨fun hh => hu (((countable_range (fun n => horizontalRow k n i)).union hh).mono ?_),
    fun t ht' hl => stationAddresses.bounded h.strict
      (hβ.trans_le (q.interleaved _ hi _ ht' hl).le)⟩
  exact fun _ hz => q.lower_address (s := id) (m := 0) h hd hi hc hx hs hβ hb hz

end InfinitaryCombinatorics.PCF

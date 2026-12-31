import InfinitaryCombinatorics
import Formalizations.Sh805

/-! 有限行、截段、驻集投影与谱条件。 -/

open Set Cardinal InfinitaryCombinatorics

section RowCaptureExample
open PCF PcfProject
universe w

/-- Once the prefix comparison holds, even all row terms over an
arbitrary seed S are captured by one initial segment. -/
example {μ : Cardinal.{w}} (hm : μ.IsSingular) (hu : ℵ₀ < μ.ord.cof)
    {c : Point μ.ord.cof → Cardinal.{w}} (hg : Monotone c)
    (hc : Factors c μ) (hb : ∀ j, μ.ord.cof < c j)
    {h : Point μ → Point μ → Point μ} (hh : CofinalTable h)
    {C S : Set (Point μ)} (hC : IsCofinal C)
    {F : Point (Order.succ μ) → Point μ → Point μ}
    {D : Set (Point (Order.succ μ))} {δ : Point (Order.succ μ)}
    (hd : D ⊆ Iio δ) (hl : δ ∈ StrictLimitPoints D)
    (hδ : μ.ord.cof < Order.cof (Iio δ))
    (hp : PrefixComparison h F D δ S C μ.ord.cof c) :
    ∃ ρ < μ, S ⊆ rowHull h F D (rowSeed C ρ) := by
  obtain ⟨i,hi⟩ := hp.subset hm hu hg hc hb hh hC hd hl hδ
  exact ⟨_,rowCut_lt hc i,fun _ hx => hi (subset_rowHull _ _ _ _ (Or.inr hx))⟩

end RowCaptureExample

section SingleBlockPpExample
open PCF PcfProject
universe w

/-- Sh:430, Claim 1.1, in the printed direction. -/
example {μ : Cardinal.{w}} (hm : μ.IsSingular) (hu : ℵ₀ < μ.ord.cof)
    (hμ : pseudopower μ = Order.succ μ) :
    strictCov (Point μ) μ (Order.succ μ.ord.cof) 2 = Order.succ μ :=
  (minimal_pp_iff_single_cover hm hu).mp hμ

/-- The maximal strict width is available with the same bound. -/
example {X : Type w} {μ : Cardinal.{w}} (hX : #X = μ) (hm : μ.IsSingular)
    (hu : ℵ₀ < μ.ord.cof) (hμ : pseudopower μ = Order.succ μ) :
    strictCov X μ μ 2 = Order.succ μ :=
  strictCov_of_minimal_pp hX hm hu hμ hm.cof_ord_lt le_rfl one_lt_two
    ((show (2 : Cardinal.{w}) ≤ ℵ₀ by simp).trans hu.le)

end SingleBlockPpExample

section SpectrumSamplesExample
open PCF PcfProject
universe w

/-- Even when the ambient product itself cannot be thinned in place,
its cofinality can be recovered on a smaller support elsewhere. -/
example {μ σ θ τ : Cardinal.{w}} {l : Point θ → Cardinal.{w}}
    (hm : μ.IsSingular) (hs : σ.IsRegular)
    (hσ : σ ≤ μ.ord.cof) (hθ : μ.ord.cof ≤ θ) (ht : θ < μ)
    (hl : ∀ ν, GammaRepresentable μ (Order.succ θ) σ ν → ν ∈ range l)
    (h : GammaRepresentable μ μ σ τ) : GammaRep μ θ σ τ :=
  (gammaRepresentable_succ_iff hm ht).mp
    ((gamma_iff_of_short_spectrum hm hs hσ hθ ht ht hl).mp h)

end SpectrumSamplesExample

section PpWidthStabilityExample
open PCF PcfProject
universe w

/-- When pp itself has a short jump over μ, it is already the
ordinary pseudopower using any larger domain bound below μ. -/
example {μ κ : Cardinal.{w}} {α : Ordinal.{w}}
    (hm : μ.IsSingular) (ha : ℵ_ α = μ)
    (hk : μ.ord.cof ≤ κ) (hκ : κ < μ)
    (hj : pseudopower μ < ℵ_ (α + (Order.succ μ.ord.cof).ord)) :
    ppAt μ κ = pseudopower μ :=
  ppAt_eq_of_short_jump hm ha le_rfl hk hκ hj

end PpWidthStabilityExample

section CompletenessCutExample
open PCF PcfProject
universe w

/-- An application also to a possibly singular completeness cutoff. -/
example {μ σ θ κ : Cardinal.{w}} {α : Ordinal.{w}}
    (hm : μ.IsSingular) (ha : ℵ_ α = μ)
    (hσ : σ ≤ μ.ord.cof) (hθ : μ.ord.cof ≤ θ)
    (ht : θ < μ) (hw : θ < κ)
    (hj : ppGammaStrict μ (Order.succ θ) σ < ℵ_ (α + (Order.succ θ).ord)) :
    ppGammaStrict μ κ σ = ppGammaStrict μ (Order.succ θ) σ := by
  simp only [ppGammaStrict,gamma_iff_of_short_jump_any hm ha hσ hθ ht hw hj]

end CompletenessCutExample

section GeneratorCutTransferExample
open PCF PcfProject
universe w

/-- From witnesses on the limit points, recover the original
spectrum inclusion for every subset of them. -/
example {I : Type w} [LinearOrder I] [WellFoundedLT I]
    {a k : I → Cardinal.{w}} {μ : Cardinal.{w}} {S : Set I}
    {B : Cardinal.{w} → Set I}
    (h : CofinalGeneratorBound a k B S μ)
    (hr : ∀ j, (a j).IsRegular) (hp : ∀ j, #I < a j)
    (hB : ∀ ν, Generates a ν (B ν))
    (hm : ∀ j, k j ≤ a j) (hg : Monotone k)
    (hc : ContinuousBelow k) (he : ∀ ξ < μ, ∃ i, ξ < k i)
    (hl : ∀ i ∈ StrictLimitPoints S, (k i).IsSingular)
    (ha : ∀ i ∈ StrictLimitPoints S, a i < μ)
    (hb : ∀ i ∈ StrictLimitPoints S, ∀ j ∈ S, j < i → a j < k i)
    (hu : ∀ i ∈ StrictLimitPoints S, pseudopower (k i) ≤ a i)
    {T : Set I} (ht : T ⊆ StrictLimitPoints S)
    {τ : Cardinal.{w}} (hτ : τ < μ) (hw : OnSupport a T τ) :
    τ ∈ range a :=
  h.transfer hr hp hB hm hg hc he hl ha hb hu τ hτ
    (hw.mono (ht.trans subset_union_right))

end GeneratorCutTransferExample

section OmegaLimitClubExample
open PCF PcfProject
universe w

/-- It already suffices that the original pp's have a bounded
finite jump on club many cuts, even a different one at each cut. -/
example {μ δ : Cardinal.{w}} {k : Point δ → Cardinal.{w}}
    (hf : FiniteRowClub k μ)
    (hm : μ.IsSingular) (hd : δ.IsRegular) (hu : ℵ₀ < δ)
    (hk : ∀ i, δ < k i) (hb : ∀ i, k i < μ)
    (hg : StrictMono k) (hc : ContinuousBelow k)
    (he : ∀ ξ < μ, ∃ i, ξ < k i)
    (hw : ∀ i, pseudopower (omegaStep (k i)) = Order.succ (omegaStep (k i)))
    {D : Set (Point δ)} (hD : IsClub D)
    (hcut : ∀ i ∈ D, Order.IsSuccLimit i → ∃ n, pseudopower (k i) ≤ finStep (k i) n) :
    OmegaOneClub k μ := by
  refine hf.omega_of_pp_cuts hm hd hu hk hb hg hc he hw hD ?_
  intro i hi hl
  obtain ⟨n,hn⟩ := hcut i hi hl
  exact hn.trans ((finStep_lt_omegaStep _ n).le.trans (Order.le_succ _))

end OmegaLimitClubExample

section FinitePacketExample
open PCF PcfProject
universe w

/-- The ceiling can be at a different finite height at every cut;
only sufficiently high rows are being asserted here. -/
example {I : Type w} [LinearOrder I] {μ : Cardinal.{w}}
    {k : I → Cardinal.{w}} {i : I} {B : Cardinal.{w} → Set (I × ℕ)}
    {C : Set I} (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #I < k j)
    (hg : StrictMono k) (hc : ContinuousBelow k) (hB : JechSystem (rowArray k) B)
    (hi : Order.IsSuccLimit i) (hs : (k i).IsSingular)
    (hm : μ.IsSingular) (hb : omegaStep (k i) < μ)
    (hw : pseudopower (k i) < omegaStep (omegaStep (k i)))
    (hrow : ∀ n : ℕ, ∀ τ < μ, OnSupport (fun j => finStep (k j) (n+1)) C τ →
      τ ∈ range (fun j => finStep (k j) (n+1))) :
    ∃ N : ℕ, ∀ n ≥ N, ∃ ε < i, ∃ r, RowPacket k B C i n ε r := by
  obtain ⟨N,hN⟩ := below_omegaStep hw
  exact ⟨N,fun n hn => rowPacket_of_pp hk hp hg hc hB hi hs hm hb
    (hN.trans_le ((finStep_strictMono _).monotone (Nat.succ_le_succ hn))) (hrow n)⟩

end FinitePacketExample

section TwoBlockClubExample
open PCF PcfProject
universe w

/-- It already suffices that the original pp's have a finite
additional jump beyond the first ω-limit on club many cuts, even a different one at each cut. -/
example {μ δ : Cardinal.{w}} {k : Point δ → Cardinal.{w}}
    (hf : FiniteRowClub k μ)
    (hm : μ.IsSingular) (hd : δ.IsRegular) (hu : ℵ₀ < δ)
    (hk : ∀ i, δ < k i) (hb : ∀ i, k i < μ)
    (hg : StrictMono k) (hc : ContinuousBelow k)
    (he : ∀ ξ < μ, ∃ i, ξ < k i)
    (hw : ∀ i, pseudopower (omegaStep (k i)) = Order.succ (omegaStep (k i)))
    {D : Set (Point δ)} (hD : IsClub D)
    (hcut : ∀ i ∈ D, Order.IsSuccLimit i → ∃ n, pseudopower (k i) ≤ finStep (omegaStep (k i)) n) :
    OmegaOneClub k μ := by
  refine hf.omega_of_two_blocks hm hd hu hk hb hg hc he hw hD ?_
  intro i hi hl
  obtain ⟨n,hn⟩ := hcut i hi hl
  exact hn.trans_lt (finStep_lt_omegaStep _ n)

end TwoBlockClubExample

section PacketCriterionExample
open PCF PcfProject
universe w

/-- A jump at an arbitrary cut cannot be cured by changing the
generator construction before treating that row. -/
example {I : Type w} [LinearOrder I] {k : I → Cardinal.{w}}
    {C : Set I} {i : I} {n : ℕ}
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #I < k j) (h : RowEscape k C i n) :
    ∀ B, JechSystem (rowArray k) B → ∀ ε < i, ∀ r, ¬ RowPacket k B C i n ε r :=
  fun _ hB _ hε _ hR => hR.no_escape hε hk hp hB h

end PacketCriterionExample

section StationaryRowEscapesExample
open PCF PcfProject
universe w

/-- Disjoint windows can be chosen *simultaneously* for all cuts
in the stationary set, even though the ultrafilters depend on both
the cut and the window. -/
example {μ δ : Cardinal.{w}} {k : Point δ → Cardinal.{w}}
    (hf : FiniteRowClub k μ)
    (hm : μ.IsSingular) (hd : δ.IsRegular) (hu : ℵ₀ < δ)
    (hk : ∀ i, δ < k i) (hb : ∀ i, k i < μ)
    (hg : StrictMono k) (hc : ContinuousBelow k)
    (he : ∀ ξ < μ, ∃ i, ξ < k i)
    (hw : ∀ i, pseudopower (omegaStep (k i)) = Order.succ (omegaStep (k i)))
    {D : Set (Point δ)} (hD : IsClub D)
    (hn : ¬ OmegaOneClub k μ) :
    ∃ C ⊆ D, IsClub C ∧ ∃ S ⊆ C, PcfProject.Stationary S ∧
      ∃ b : ℕ → ℕ, StrictMono b ∧
        ∀ i ∈ S, ∀ t : ℕ, ∃ m ∈ Ico (b t) (b (t+1)), RowEscape k C i m := by
  obtain ⟨C,hc',hC,_,R,hR,N,S,hs,hS,h⟩ :=
    hf.stationary_windows_of_failure hm hd hu hk hb hg hc he hw hD hn
  let b : ℕ → ℕ := Nat.rec N (fun _ z => R z + 1)
  have hmono : StrictMono b := strictMono_nat_of_lt_succ (fun n =>
    Nat.lt_succ_of_le (hR (b n)))
  refine ⟨C,hc',hC,S,hs,hS,b,hmono,?_⟩
  intro i hi t
  obtain ⟨m,hm',hm''⟩ := (h i hi).2.2.2.2 (b t) (hmono.monotone (Nat.zero_le t))
  exact ⟨m,⟨hm'.1,Nat.lt_succ_of_le hm'.2⟩,hm''⟩

end StationaryRowEscapesExample

section CutPseudopowersExample
open PCF PcfProject
universe w

/-- At width cf L, the large alternative has constant width at all
cuts, not just on a cofinal set of successor indices. -/
example {L : Cardinal.{w}} (hm : L.IsSingular) (hu : ℵ₀ < L.ord.cof)
    (h : ¬ EventuallyGammaClosed L (Order.succ L.ord.cof) ℵ₀) :
    ∃ c : Point L.ord.cof → Cardinal.{w}, StrictMono c ∧ ContinuousBelow c ∧
      (∀ i, c i < L) ∧ (∀ ξ < L, ∃ i, ξ < c i) ∧
      ∀ i, (c i).IsSingular ∧ L ≤ ppAt (c i) L.ord.cof := by
  obtain ⟨c,hg,hc,hb,he,hp⟩ := large_pp_sequence hm hu hu.le hm.cof_ord_lt h
  refine ⟨c,hg,hc,fun i => (hb i).2,he,fun i => ?_⟩
  have hw := (Order.cof_le_cardinalMk _).trans (initial_small i).le
  simpa only [add_eq_max hu.le,max_eq_left hw] using hp i

end CutPseudopowersExample

section PpStrataExample
open PCF PcfProject
universe w

/-- Countable-cofinality crossings on a cofinal subset are already
enough to get ordinary crossings on a club of the original indices. -/
example {L δ : Cardinal.{w}} {k : Point δ → Cardinal.{w}}
    (hm : L.IsSingular) (hd : δ.IsRegular) (hu : ℵ₀ < δ)
    (hg : StrictMono k) (hc : ContinuousBelow k)
    (hb : ∀ i, k i < L) (he : ∀ ξ < L, ∃ i, ξ < k i)
    (h : IsCofinal {i | Order.IsSuccLimit i ∧ (k i).IsSingular ∧
      Order.cof (Iio i) = ℵ₀ ∧ L ≤ pseudopower (k i)}) :
    ∃ C : Set (Point δ), IsClub C ∧ ∀ i ∈ C, L ≤ pseudopower (k i) := by
  obtain ⟨C,hC,hp⟩ := (cofinal_pp_iff_club_above hm hd hg hc hb he isRegular_aleph0 hu).mp h
  refine ⟨C,hC,fun i hi => ?_⟩
  obtain ⟨hs,hsi,hg'⟩ := hp i hi
  exact hg' ((isRegular_cof (isSuccLimit_ord hsi.aleph0_le)).aleph0_le.trans_eq
    (hc.cof_eq_at hg hs))

end PpStrataExample

section DiagonalPpCutoffExample
open PCF PcfProject
universe w

/-- For cofinality ω₁ the classification gives an unconditional
club dichotomy, with a common bound L rather than a moving successor. -/
example {L : Cardinal.{w}} {k : Point (Order.succ ℵ₀) → Cardinal.{w}}
    (hm : L.IsSingular) (hg : StrictMono k) (hc : ContinuousBelow k)
    (hb : ∀ i, k i < L) (he : ∀ ξ < L, ∃ i, ξ < k i) :
    ∃ C, IsClub C ∧ ((∀ i ∈ C, L ≤ pseudopower (k i)) ∨
      ∀ i ∈ C, pseudopower (k i) < L) := by
  obtain ⟨ρ,hr⟩ := ppCutoff_exists L (isRegular_succ (le_refl ℵ₀))
  obtain ⟨C,hC,h⟩ := PpCutoff.classification_succ le_rfl hr hm hg hc hb he
  refine ⟨C,hC,?_⟩
  by_cases hp : ρ ≤ ℵ₀
  · left
    intro i hi
    obtain ⟨hl,hs,hiff⟩ := h i hi
    exact hiff.mpr (hp.trans
      ((isRegular_cof (isSuccLimit_ord hs.aleph0_le)).aleph0_le.trans_eq (hc.cof_eq_at hg hl)))
  right
  intro i hi
  exact lt_of_not_ge fun hh => hp (((h i hi).2.2.mp hh).trans
    ((Order.cof_le_cardinalMk _).trans (Order.lt_succ_iff.mp (initial_small i))))

end DiagonalPpCutoffExample

section RowGapThresholdExample
open PCF PcfProject
universe w

/-- At ω₁ the gap hypothesis uses ordinary pp. There is no need
to widen the products at countable limit cuts. -/
example {μ : Cardinal.{w}} {k : Point (Order.succ ℵ₀) → Cardinal.{w}}
    (hf : FiniteRowClub k μ) (hm : μ.IsSingular)
    (hk : ∀ i, Order.succ ℵ₀ < k i) (hb : ∀ i, k i < μ)
    (hg : StrictMono k) (hc : ContinuousBelow k)
    (he : ∀ ξ < μ, ∃ i, ξ < k i)
    (hw : ∀ i, pseudopower (omegaStep (k i)) = Order.succ (omegaStep (k i)))
    {D : Set (Point (Order.succ ℵ₀))} (hD : IsClub D)
    (hgap : ∀ i ∈ D, Order.IsSuccLimit i →
      ∀ t, omegaStep (k i) ≤ k t → pseudopower (k i) < omegaStep (k t)) :
    OmegaOneClub k μ := by
  exact hf.omega_of_alephOne_gap hm hk hb hg hc he hw hD hgap

end RowGapThresholdExample

section PrescribedPpSegmentsExample
open PCF PcfProject
universe w

/-- A single cutoff handles arbitrary admissible intermediate
singulars, not only entries in the given cofinal sequence. -/
example {L θ δ σ : Cardinal.{w}} {k : Point δ → Cardinal.{w}}
    (h : EventuallyGammaClosed L θ σ)
    (hm : L.IsSingular) (hd : δ.IsRegular) (hu : ℵ₀ < δ)
    (hr : θ.IsRegular) (ht : θ < L)
    (hg : StrictMono k) (hc : ContinuousBelow k)
    (hb : ∀ i, k i < L) (he : ∀ η < L, ∃ i, η < k i) :
    ∃ ξ < L, θ ≤ ξ ∧ ∃ C : Set (Point δ), IsClub C ∧ ∀ i ∈ C, ∀ η,
      ξ < η → η < k i → η.IsSingular → σ ≤ η.ord.cof → η.ord.cof < θ →
      ppGammaStrict η θ σ < k i := by
  obtain ⟨ξ,hξ,ht',C,hC,ha⟩ :=
    (eventuallyGammaClosed_iff_prescribed_club hm hd hu hr ht hg hc hb he).mp h
  exact ⟨ξ,hξ,ht',C,hC,fun i hi => (ha i hi).2.2.2⟩

end PrescribedPpSegmentsExample

section RowGapLocationExample
open PCF PcfProject
universe w

/-- A stationary set of low cuts already forces the internal
alternative, and we can test arbitrarily high individual rows. -/
example {μ θ : Cardinal.{w}} {k : Point (Order.succ θ) → Cardinal.{w}}
    (hf : FiniteRowClub k μ)
    (hm : μ.IsSingular) (hθ : ℵ₀ ≤ θ) (hk : ∀ i, Order.succ θ < k i)
    (hb : ∀ i, k i < μ) (hg : StrictMono k) (hc : ContinuousBelow k)
    (he : ∀ ξ < μ, ∃ i, ξ < k i)
    (hw : ∀ i, pseudopower (omegaStep (k i)) = Order.succ (omegaStep (k i)))
    (hlow : PcfProject.Stationary {i | ppAt (k i) θ < μ})
    (hn : ¬ OmegaOneClub k μ) (b : ℕ) :
    ∃ C : Set (Point (Order.succ θ)), IsClub C ∧ ∃ i ∈ C, ∃ m ≥ b, ∃ t,
      i < t ∧ t ∉ C ∧ (∀ j ∈ C, i < j → t < j) ∧
        RowCutTcf k C i m (finStep (k t) (m+1)) := by
  rcases hf.high_or_internal hm hθ hk hb hg hc he hw hn with ⟨D,hD,h⟩ | h
  · obtain ⟨i,hi,hD'⟩ := stationary_meets_club hlow hD
    exact ((h i hD').2.2.not_gt hi).elim
  obtain ⟨C,_,hC,_,R,_,N,S,hsub,hS,hs⟩ := h _ IsClub.univ
  obtain ⟨i,hi,hi'⟩ := stationary_meets_club hS hC
  obtain ⟨m,hmb,t,hit,hnt,hb',_,_,hr⟩ := (hs i hi).2.2.2.2 (max N b) (le_max_left _ _)
  exact ⟨C,hC,i,hi',m,(le_max_right _ _).trans hmb.1,t,hit,hnt,hb',hr⟩

end RowGapLocationExample

section UnsplitCutsExample
open PCF PcfProject
universe w
variable {J : Type w} {d : J → Cardinal.{w}} {S : Set J} {ρ : Cardinal.{w}}

/-- Peel a given representative *inside* it. The smaller support
does not merely contain its coordinate labels; it contains each
spectral fibre it meets, for every choice of the witnessing ultra. -/
example (hr : ∀ j, (d j).IsRegular) (hp : ∀ j, #J < d j)
    (hg : Generates d ρ S) :
    ∃ T ⊆ S, Generates d ρ T ∧ pcfClosure d T = T ∧
      ∀ τ, OnSupport d T τ → ¬ OnSupport d Tᶜ τ := by
  obtain ⟨T,⟨ht,hg'⟩,hu⟩ := hg.unsplit_subset hr hp
  exact ⟨T,ht,hg',hu.closed hr,hu⟩

end UnsplitCutsExample

section SpectralKernelExample
open PCF PcfProject
universe w
variable {J : Type w} {d : J → Cardinal.{w}}

/-- Use all spectral labels. A failed choice produces one diagonal
witness, not an arbitrary family of pairwise failures. -/
example (hr : ∀ j, (d j).IsRegular) (hp : ∀ j, #J < d j)
    (hn : ¬ ∃ C, SpectralSystem d (fun x : {ν // Possible d ν} => x.val) C) :
    ∃ B : {ν // Possible d ν} → Set J,
      (∀ x, Generates d x.val (B x) ∧ UnsplitSpectrum d (B x)) ∧
      ∃ y, SpectralLeak d (fun x : {ν // Possible d ν} => x.val) B y := by
  classical
  let X := {ν // Possible d ν}
  let b := fun x : X => x.val
  choose A hA using fun x : X => progressive_generator hr hp x.property
  choose B hB using fun x => (hA x).unsplit_subset hr hp
  refine ⟨B,fun x => ⟨(hB x).1.2,(hB x).2⟩,?_⟩
  have hmain := spectralSystem_iff_no_leak (b := b) hr hp Subtype.val_injective
    (fun τ => ⟨fun h => ⟨⟨τ,h⟩,rfl⟩,by rintro ⟨x,rfl⟩; exact x.property⟩)
  by_contra! h
  exact hn (hmain.mpr ⟨B,fun x => (hB x).1.2,fun x => (hB x).2,h⟩)

end SpectralKernelExample

section PersistentPacketExample
open PCF PcfProject
universe w
variable {η μ : Cardinal.{w}} {b : Point η → Cardinal.{w}}

/-- The same missing label realizes every free choice on the selected
levels. In particular, we do not choose a single selector of the
finite packets and tacitly claim that it has the required tcf. -/
example (hf : FiniteRowClub b μ) (hd : η.IsRegular) (hu : ℵ₀ < η)
    (hk : ∀ i, η < b i) (hg : StrictMono b) (hc : ContinuousBelow b)
    (he : ∀ ξ < μ, ∃ i, ξ < b i)
    (hw : ∀ i, pseudopower (omegaStep (b i)) = Order.succ (omegaStep (b i)))
    (hbad : ¬ OmegaOneClub b μ) (D : Set (Point η)) (hD : IsClub D) :
    ∃ E ⊆ D, IsClub E ∧ ∃ τ < μ,
      OnSupport (fun i => Order.succ (omegaStep (b i))) E τ ∧
      τ ∉ range (fun i => Order.succ (omegaStep (b i))) ∧
      ∃ (F : ℕ → Set (Point η)) (R : Set ℕ) (t : Point η),
        (∀ n, (F n).Finite) ∧ IsCofinal R ∧ Order.cof (Iio t) = ℵ₀ ∧
        ∀ V : PcfProject.Ideal ℕ, V.IsUltrafilterDual → V.Eventually (· ∈ R) →
          (∀ m, V.Eventually fun n => m ≤ n) →
          ∃ U : PcfProject.Ideal (Point η × ℕ), U.IsUltrafilterDual ∧
            (∀ S : Set ℕ, U.Eventually (· ∈ (packetIndex F S)) ↔ V.Eventually (· ∈ S)) ∧
            U.Eventually (fun p => rowArray b p < b t) ∧
            (∀ ξ < b t, U.Eventually (fun p => ξ < rowArray b p)) ∧
            HasTrueCofinality (frame (rowArray b) U) (length τ) := by
  obtain ⟨E,hE,hc',τ,ht,hactual,hmiss,F,R,t,hF,hR,_,hco,_⟩ :=
    hf.countable_packet_of_failure hd hu hk hg hc he hw hbad hD
  exact ⟨E,hE,hc',τ,ht,hactual,hmiss,F,R,t,hF.1,hR.1,hco,fun _ =>
    hR.lift_ultra hF (fun i => (hu.trans (hk i)).le) (fun i => (mk_ord_toType η).trans_lt (hk i))⟩

end PersistentPacketExample

section PacketGateExample
open PCF PcfProject
universe w
variable {I : Type w} {k : I → Cardinal.{w}} {B : Cardinal.{w} → Set (I × ℕ)}
  {F : ℕ → Set I} {p : I → ℕ → I} {T : Set I} {τ : Cardinal.{w}}
  {W : PcfProject.Ideal (I × ℕ)}

/-- Preserve the readout of each fixed finite row, with no upper
bound on its label, and independently keep one large set per row. -/
example (h : GateRealization k B F p T τ W) (hk : ℵ₀ ≤ #T)
    (Z : ℕ → Set (I × ℕ)) (hz : ∀ n, W.Eventually (· ∈ (Z n))) :
    ∃ (g : I → ℕ) (V : PcfProject.Ideal I), SinglePacketGraph k F p V (fun _ => univ) τ g ∧
      (∀ n, V.Eventually fun i => (i,g i) ∈ Z n) ∧
      ∀ n (ρ : Cardinal.{w}),
        HasTrueCofinality (frame (fun z => finStep (k z.1) (n+1)) W) (length ρ) ↔
          HasTrueCofinality (frame (fun i => finStep (k i) (n+1)) V) (length ρ) := by
  obtain ⟨_,_,_,_,_,h⟩ := h
  have hc : #(ULift.{w} ℕ) ≤ #T := by simpa [mk_nat] using hk
  obtain ⟨g,V,hg,_⟩ := h _ hc (fun n => Z n.down) (fun _ => hz _)
    (fun n z => (z.1,n.down+1))
  exact ⟨g,V,hg.packet,fun n => hg.keep ⟨n⟩,fun n => hg.readout ⟨n⟩⟩

end PacketGateExample

section OmegaSquareExample
open PCF PcfProject
universe w
variable {δ μ τ : Cardinal.{w}} {k : Point δ → Cardinal.{w}}
  {C : Set (Point δ)} {i : Point δ} {U : PcfProject.Ideal (Point δ)}

/-- Local completeness below the ω² cap at an uncountably cofinal
cut. Neither least failure nor a preassigned Fréchet trace occurs. -/
example (h : CutLaw C i U)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hc : ContinuousBelow k) (hg : StrictMono k)
    (hx : i ∈ StrictLimitPoints C) (hs : (k i).IsSingular)
    (hw : ∀ j, pseudopower (omegaStep (k j)) = Order.succ (omegaStep (k j)))
    (hr : ∀ n : ℕ, ∀ ρ < μ, OnSupport (fun j => finStep (k j) (n+1)) C ρ →
      ρ ∈ Set.range (fun j => finStep (k j) (n+1)))
    (hcf : Order.cof (Iio i) ≠ ℵ₀) (hlt : τ < μ)
    (ht : HasTrueCofinality (frame (horizontalRow k 0) U) (length τ))
    (hle : τ ≤ omegaSquareStep (k i)) :
    τ ∈ Set.range (horizontalRow k 0) := by
  by_contra hn
  exact hle.not_gt (h.omegaSquare_lt hk hp hc hg hx hs hw hr hcf hlt ht hn)

end OmegaSquareExample

section ReflectedRowExample
open PCF PcfProject
universe w
variable {δ μ τ : Cardinal.{w}} {k : Point δ → Cardinal.{w}}
  {C : Set (Point δ)} {i j : Point δ} {d : ℕ} {B : Cardinal.{w} → Set (Point δ × ℕ)}
  {U : Ideal (Point δ)}

/-- A single law also witnesses all separate late-row exits. -/
example (hk : ∀ j, ℵ₀ ≤ k j) (hl : CutLaw C i U)
    (h : FullRowsOn k U i d τ) : FullRowExit k C i d :=
  h.escapes hk hl

/-- Any represented terminal label below μ captures this anchor. -/
example (ha : RowAnchor μ B j U)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hw : ∀ j, pseudopower (omegaStep (k j)) = Order.succ (omegaStep (k j)))
    (hB : JechSystem (rowArray k) B) (hC : TracePlateau k μ B C d)
    (hu : CutLaw C i U) (hl : τ < μ)
    (ht : HasTrueCofinality (frame (horizontalRow k 0) U) (length τ)) : (j,0) ∈ B τ :=
  ha.terminal hk hw hB hC hu hl (terminal_generator_large hk hp hB hu.ultra ht)

end ReflectedRowExample

section RecurrentTerminalPrefixExamples
open PCF PcfProject
universe w
variable {δ μ : Cardinal.{w}} {k b : Point δ → Cardinal.{w}}
  {G : Cardinal.{w} → Set (Point δ × ℕ)} {i j : Point δ}
  {E Q T S : Set (Point δ)} {V : Point δ → PcfProject.Ideal (Point δ)}

/-- The very same readings work on a chosen cofinal subfamily. -/
example (h : RecurrentPrefixTower k μ G E Q T V b) (hs : S ⊆ T)
    (hi : i ∈ StrictLimitPoints S) :
    HasTrueCofinality (frame b (cutWindow (S ∩ Iio i) i hi.1)) (length (b i)) :=
  h.restrict hs hi

/-- Missing labels at different cuts are interleaved with the original bases,
not merely listed in a second auxiliary spectrum. -/
example (h : RecurrentPrefixTower k μ G E Q T V b)
    (hi : i ∈ T) (hj : j ∈ T) (hlt : i < j) (hn : b i ∉ range (horizontalRow k 0)) :
    omegaSquareStep (k i) < b i ∧ b i < k j ∧ G (b i) ⊆ G (b j) :=
  ⟨h.sharp i hi hn,h.interleaved i hi j hj hlt,h.nested j hj i hi hlt.le⟩
end RecurrentTerminalPrefixExamples

section TowerNonreflectionExamples
open PCF PcfProject
universe w
variable {δ μ : Cardinal.{w}} {k b : Point δ → Cardinal.{w}}
  {G : Cardinal.{w} → Set (Point δ × ℕ)} {E Q T S : Set (Point δ)}
  {i : Point δ} {V : Point δ → PcfProject.Ideal (Point δ)}

example (h : RecurrentPrefixTower k μ G E Q T V b)
    (hu : ℵ₀ < δ) (hp : ∀ j, #(Point δ) < k j)
    (hg : StrictMono k) (hc : ContinuousBelow k)
    (hi : ℵ₀ < Order.cof (Iio i)) (hs : S ⊆ T) (href : ReflectsAt S i)
    (hcap : ∀ j ∈ S, b j ≤ horizontalRow k 0 j) : b i ≤ horizontalRow k 0 i :=
  h.reflected_bound NormalHeight.base.block.succ hu hp hg hc hi hs href hcap

example (h : RecurrentPrefixTower k μ G E Q T V b)
    (hu : ℵ₀ < δ) (hp : ∀ j, #(Point δ) < k j)
    (hg : StrictMono k) (hc : ContinuousBelow k)
    (hi : ℵ₀ < Order.cof (Iio i)) (ht : i ∈ T) (hm : b i ∉ range (horizontalRow k 0)) :
    ∃ D : Set (Iio i), IsClub D ∧ ∀ j ∈ D, j.val ∈ T →
      omegaSquareStep (k j.val) < b j.val ∧ horizontalRow k 0 j.val < b j.val :=
  h.missed_reflection hu hp hg hc hi ht hm

end TowerNonreflectionExamples

section CommonRawLawsExamples
open PCF PcfProject Set
universe w
variable {δ μ : Cardinal.{w}} {k b : Point δ → Cardinal.{w}}
  {i j : Point δ} {E Q T C Y : Set (Point δ)}
  {V : Point δ → PcfProject.Ideal (Point δ)} {G : Cardinal.{w} → Set (Point δ × ℕ)}
  {U : PcfProject.Ideal (Point δ)} {z : Point δ → ℕ} {P : Finset Cardinal.{w}}

example (p : FullCarrierAt k b T Y z P i V) (hu : CutLaw T i U) :
    HasTrueCofinality (frame (horizontalRow k 0) (V i)) (length (b i)) ∧
      HasTrueCofinality (frame (horizontalRow k 0) (U.fubini V)) (length (b i)) ∧
      ∃ ν, horizontalRow k 0 i < ν ∧ ν ≤ b i ∧ ν ∉ P ∧
        HasTrueCofinality (frame (fun l => horizontalRow k (z l+1) l) (U.fubini V)) (length ν) := by
  obtain ⟨ν,_,hl,hu',hn,ht⟩ := (p.2 _ hu).select (fun l => z l+1)
    (fun _ _ => Or.inr (Nat.lt_succ_self _))
  exact ⟨p.1.terminal,(p.2 _ hu).terminal,ν,hl,hu',hn,ht⟩

example (q : RecurrentPrefixTower k μ G E Q T V b) (h : CutRowData k μ G C)
    (hq : Q ⊆ E) (hi : i ∈ T) (hh : horizontalRow k 0 i < b i) :
    ∃ Y z P, FullCarrierAt k b T Y z P i V ∧
      ∃ x < i, ∀ j ∈ T, x < j → CutLaw Y j (V j) := by
  obtain ⟨P,x,Y,z,_,_,hx,_,hp,ha,_⟩ := q.common_raw_laws h hq hi hh
    (R := ∅) (by simp)
  exact ⟨Y,z,P,hp,x,hx,fun _ hj => ha _ (q.active hj)⟩

end CommonRawLawsExamples

section FirstGapRigidityExamples
open PCF PcfProject Set Cardinal
universe w
variable {δ : Cardinal.{w}} {k : Point δ → Cardinal.{w}}
  {i t : Point δ} {a : ℕ} {e : ℕ → Point δ} {c : ℕ → Cardinal.{w}}

example (z : GapCutOmission k i t a e c) {U : PcfProject.Ideal (Point δ)}
    (hu : U.IsUltrafilterDual) (he : ((PcfProject.Ideal.finiteSet ℕ).pushforward e).Le U)
    (R : ℕ) :
    ∃ n ≥ R, ∃ r ≥ R,
      ∀ s : Point (c (n+1)) → Section (fun j => finStep (k j) (a+n+1)),
        RowScale ((PcfProject.Ideal.finiteSet ℕ).pushforward e) s →
        PcfProject.Stationary {β : Point (c (n+1)) | Order.cof (Iio β) = finStep (k t) (r+1) ∧
          ∃ g, ScaleCut ((PcfProject.Ideal.finiteSet ℕ).pushforward e) s β g ∧
            (∀ ρ < k i, ((PcfProject.Ideal.finiteSet ℕ).pushforward e).Eventually
              fun j => ρ < (g j).cof) ∧ U.Eventually fun j => (g j).cof < k j} := by
  obtain ⟨n,hn,r,hr,p⟩ := z U hu he R
  exact ⟨n,hn,r,hr,p.original⟩
end FirstGapRigidityExamples

section MixedLowCutsExamples
open PCF PcfProject Set Cardinal
universe w
variable {δ μ : Cardinal.{w}} {k : Point δ → Cardinal.{w}}
  {i : Point δ} {e : ℕ → Point δ} {S C : Set (Point δ)} {R : ℕ}
  {G : Cardinal.{w} → Set (Point δ × ℕ)}
  {y : ℕ → Point δ → Cardinal.{w}} {A : Point δ → ℕ}

example (s : LowCutLayer k S i R e y A)
    (hr : CutRowData k μ G C) {P : PcfProject.Ideal (Point δ × ℕ)} (hp : P.IsProper)
    (he : ((PcfProject.Ideal.finiteSet ℕ).pushforward e).Le (P.pushforward Prod.fst))
    (hw : HeightDiverges P Prod.snd) :
    HasTrueCofinality (frame (fun z => clipCut y A z.2 z.1) P)
      (length (horizontalRow k 0 i)) := by
  refine s.mixed_read hr ?_ hp he hw
  have hδ : #(Point δ) = δ := mk_ord_toType _
  simp only [mk_prod,mk_nat,lift_uzero,lift_aleph0,hδ]
  exact (mul_le_mul' le_rfl hr.uncountable.le).trans_eq (mul_eq_self hr.uncountable.le)

end MixedLowCutsExamples

section JointCutReadersExamples
open PCF PcfProject Set Cardinal
universe w
variable {δ μ τ : Cardinal.{w}} {k : Point δ → Cardinal.{w}}
  {i : Point δ} {e : ℕ → Point δ} {S C : Set (Point δ)} {R : ℕ}
  {G : Cardinal.{w} → Set (Point δ × ℕ)}
  {x : Point δ → ℕ → Point δ} {q : Point δ → Point δ}
  {v : Point δ → ℕ → Point δ → Cardinal.{w}} {H : Point δ → Point δ → ℕ}
  {K : PcfProject.Ideal (Point δ)} {P : PcfProject.Ideal (Point δ × ℕ)}

example (z : LowCutAssembly k S i R e x v H q) (hr : CutRowData k μ G C)
    (hk : K.IsProper) (he : ((PcfProject.Ideal.finiteSet ℕ).pushforward e).Le K)
    (hp : P.IsProper) (hl : (stationCylinder (K.fubini (innerCutLaw x))).Le P) :
    HasTrueCofinality (frame (fun p => widthAssigned k R (q p.1,p.2)) P) (length τ) ↔
    HasTrueCofinality (frame (jointLow v H q) P) (length τ) :=
  z.joint_iff hr hk he hp (stationCylinder_le.mp hl)

example (z : LowCutAssembly k S i R e x v H q) (hr : CutRowData k μ G C)
    (hk : K.IsProper) (he : ((PcfProject.Ideal.finiteSet ℕ).pushforward e).Le K)
    (hp : P.IsProper) (hl : (K.fubini (innerCutLaw x)).Le (P.pushforward Prod.fst)) :
    HasTrueCofinality (frame (widthAssigned k R) (P.pushforward (pairOwner q))) (length τ) ↔
    HasTrueCofinality (frame (jointLow v H q) P) (length τ) :=
  z.joint_projected hr hk he hp hl

end JointCutReadersExamples

section TerminalColumnStrongExamples
open PCF PcfProject Set Cardinal
universe w
variable {δ μ τ : Cardinal.{w}} {k p q : Point δ → Cardinal.{w}}
  {G : Cardinal.{w} → Set (Point δ × ℕ)} {C E T D S H : Set (Point δ)}
  {U : PcfProject.Ideal (Point δ)} {a d b : ℕ} {i j : Point δ}

example (h : CutRowData k μ G C) (w : NestedTrace k μ G E d)
    (u : CutLaw E i U) (ht : HasTrueCofinality (frame (horizontalRow k 0) U) (length τ)) :
    PrefixTop k E i τ := w.maximum h u ht

example (h : CutRowData k μ G C) (z : TerminalColumnPair k μ G E T D d b p q)
    (he : ∀ ξ < μ, ∃ i, ξ < k i) (hl : τ < μ) (ht : OnSupport p D τ) :
    ¬ OnSupport q D τ := z.disjoint h he hl ht

example (h : CutRowData k μ G C) (z : TerminalColumnPair k μ G E T D d b p q)
    (hi : i ∈ T ∩ D) (hj : FirstBlockExit k i j) :
    horizontalRow k 0 j ≤ pseudopower (k i) :=
  ((z.exact h hi).2.2.2 j hj).trans (z.exact h hi).2.2.1.2.2.1

example (h : CutRowData k μ G C) (z : TerminalColumnPair k μ G E T D d b p q)
    (hd : δ.IsRegular) (he : ∀ ξ < μ, ∃ i, ξ < k i)
    (hs : S ⊆ E) (hS : PcfProject.Stationary S)
    (ht : H ⊆ T) (hH : PcfProject.Stationary H) :
    ∃ A ⊆ S, ∃ B ⊆ H, PcfProject.Stationary A ∧ PcfProject.Stationary B ∧
      ∃ n ≥ a, MenuApart k A B n n μ ∧
        (∀ i ∈ T ∩ D, ∀ U, CutLaw A i U → FullRowsOn k U i n (p i)) ∧
        (∀ i ∈ E ∩ D, ∀ U, CutLaw B i U → FullRowsOn k U i n (q i)) := by
  obtain ⟨A,hA,B,hB,ha,hb,n,hn,_,_,_,v,u,_,_,hh⟩ := z.strong h hd he hs hS ht hH a
  exact ⟨A,hA.trans inter_subset_left,B,hB.trans inter_subset_left,ha,hb,
    n,hn,hh,v.full,u.full⟩

end TerminalColumnStrongExamples

section SpectralPastingExample
open PCF PcfProject
universe w
variable {I X : Type w} {a : I → Cardinal.{w}} {b : X → Cardinal.{w}}

/-- Nest on the *whole* spectrum. No separation of the two pieces
or their spectra is needed. -/
example (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i)
    (S T : Set I) (hc : S ∪ T = Set.univ)
    (hs : ∀ μ, FactorLimit (fun i : S => a i.val) μ → ℵ_ μ.ord ≠ μ)
    (ht : HasSpectralSystem (fun i : T => a i.val)) :
    ∃ C, SpectralSystem a (fun x : {ν // Possible a ν} => x.val) C :=
  HasSpectralSystem.of_cover (S := S) (T := T) hr hp
    (fun i => show i ∈ S ∪ T by rw [hc]; exact mem_univ i)
    (spectral_of_no_fixed_limit (fun i => hr i.val)
      (fun i => (mk_set_le S).trans_lt (hp i.val)) hs) ht

/-- Every positive subrelation of the same obstruction still has
a small list of strictly lower labels returning the same τ. -/
example [Infinite I] (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i)
    (hb : ∀ x, Possible a (b x)) (hf : ∀ τ, Possible a τ → τ ∈ range b)
    (hn : ¬ ∃ C, SpectralSystem a b C) :
    ∃ (Z : Ideal (I × X)) (τ : Cardinal.{w}), Z.IsUltrafilterDual ∧
      HasTrueCofinality (frame a (Z.pushforward Prod.fst)) (length τ) ∧
      ∀ R : Set (I × X), ¬ Z.Small (· ∈ R) →
        SmallOn b #I {x | b x < τ ∧ OnSupport a {i | (i,x) ∈ R} (b x)} τ := by
  obtain ⟨Z,_,τ,hu,_,hc,_,_,_,_,hR⟩ :=
    spectralPairIdeal.obstruction hr hp hb hf hn
  exact ⟨Z,τ,hu,hc,fun R h => (hR R h).2⟩

end SpectralPastingExample

section SpectralBatchesExample
open PCF PcfProject
universe w
variable {I D : Type w} {a : I → Cardinal.{w}} {κ μ : Cardinal.{w}}

/-- All inner labels, arbitrary repetitions, and the given test list. -/
example (hr : ∀ i, (a i).IsRegular) (hw : ℵ₁ ≤ κ)
    (hi : #I ≤ κ) (ha : ∀ i, Order.succ κ < a i) (hd : #D ≤ κ)
    (T : D → Set I) (b : Set I → Cardinal.{w}) (hb : ∀ l, Possible a (b l)) :
    ∃ B : Set I → Set I, (∀ l, Generates a (b l) (B l)) ∧
      ∀ d τ, (belowIdeal a τ).Small (· ∈ (T d)) →
        (belowIdeal a τ).Small (· ∈ (spectralExpansion a b B (T d))) :=
  spectral_tests_on_tail hr hw hi ha hd T b hb

/-- Only the upper portion of the actual spectrum has a size bound. -/
example (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i)
    (hm : μ.IsSingular) (hcf : μ.ord.cof = ℵ₀) (hi : #I < μ)
    (hs : ∀ ν < μ, HasSpectralSystem (fun i : {i // a i < ν} => a i.val))
    (hc : #{τ // Possible a τ ∧ μ ≤ τ} ≤ Cardinal.lift.{w+1} μ) :
    ∃ C, SpectralSystem a (fun x : {ν // Possible a ν} => x.val) C :=
  HasSpectralSystem.of_singular_boundary hr hp hm hcf hi hs hc

/-- Countable products: no global pseudopower hypothesis. -/
example [Countable I] (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i)
    (h : ∀ θ, FactorLimit a θ → θ.IsSingular → ℵ_ θ.ord = θ →
      pseudopower θ < ℵ_ (θ.ord + (Order.succ ℵ₀).ord)) :
    HasSpectralSystem a :=
  spectral_of_local_short_jump hr hp h

end SpectralBatchesExample

section SpectralIncidenceExample
open PCF PcfProject
universe w
variable {I X : Type w} {a : I → Cardinal.{w}} {b : X → Cardinal.{w}}

/-- The local bound is on an auxiliary family, not on the size of the
spectrum or on the nested family returned by the theorem. -/
example (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i)
    (G : X → Set I) (gen : ∀ x, Generates a (b x) (G x))
    (all : ∀ ν, Possible a ν → ν ∈ range b)
    (sparse : ∀ i, #{x // i ∈ G x} < a i) :
    ∃ C, SpectralSystem a (fun x : {ν // Possible a ν} => x.val) C :=
  LightIncidence.system sparse hr hp all gen

/-- Test the cut at each singular limit separately, including limits
of uncountable cofinality. -/
example (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i)
    (bound : ∀ μ, FactorLimit a μ →
      ppGammaStrict μ (Order.succ #I) ℵ₀ < ℵ_ (μ.ord + (Order.succ μ).ord)) :
    ∃ C, SpectralSystem a (fun x : {ν // Possible a ν} => x.val) C := by
  change HasSpectralSystem a
  by_contra h
  obtain ⟨μ,hl,_,_,_,jump⟩ := spectral_trace_jump hr hp h
  exact (bound μ hl).not_ge jump

/-- Only excessive load outside a test is charged. The test table
and the generator table can be unrelated. -/
example (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i)
    (sep : SeparatedRanks b) (inj : Function.Injective b)
    (all : ∀ ν, Possible a ν → ν ∈ range b)
    (G W : X → Set I) (g : ∀ x, Generates a (b x) (G x))
    (w : ∀ x, Generates a (b x) (W x))
    (ok : ∀ x, (belowIdeal a (Order.succ (b x))).Small (· ∈ (spectralExcess a b G (W x)))) :
    ∃ C, SpectralSystem a (fun x : {ν // Possible a ν} => x.val) C :=
  sep.system_of_excess hr hp inj all g w ok

/-- The tests may ignore different labels. Each label is ignored on
only finitely many tests, apart from the common light book. -/
example (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i)
    (sep : ∀ θ, θ.IsRegular → ∃ ρ < θ, ∀ ν, Possible a ν → ν < θ → ν ≤ ρ)
    (Λ : Set Cardinal.{w}) (book : LightBook a Λ)
    (D : Cardinal.{w} → Set Cardinal.{w}) (finite : FiniteCredits D)
    (pay : ∀ ν, Possible a ν → AffordableTest a (Λ ∪ D ν) ν) :
    ∃ C, SpectralSystem a (fun x : {ν // Possible a ν} => x.val) C :=
  book.system_of_credits hr hp sep D finite pay

/-- No progressivity on the second product is assumed. -/
example (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i)
    (hi : ℵ₀ ≤ #I) (hb : ∀ x, Possible a (b x))
    {ν : Cardinal.{w}} (hn : Possible a ν) (D : Set X)
    (hit : ∀ T, Generates a ν T → ∃ x ∈ D, OnSupport a T (b x)) :
    SmallOn b #I D ν :=
  (smallOn_iff_meets_generators hr hp hi hb hn D).mpr hit

/-- This compares actual ranks on each restriction, not merely
the rows at indices which occur as raw factors. -/
example (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i)
    (width : ∀ μ, WideTrace a μ → #{ν // FirstAtom a μ ν} ≤ lift.{w+1} μ)
    (barrier : ∀ μ, WideTrace a μ → ∀ χ ∈ FixedFrontier a, μ < χ →
      (∀ ρ < χ, ∃ ν, FirstAtom a μ ν ∧ ρ < ν ∧ ν < χ) →
      #{ν // FirstTrace a μ ν} ≤ lift.{w+1} χ) :
    ∃ C, SpectralSystem a (fun x : {ν // Possible a ν} => x.val) C :=
  spectral_of_atom_frontiers hr hp width barrier

/-- No finite-frontier, rank-separation or second-product size
assumption is made in the necessary condition. -/
example (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i)
    (bad : ¬HasSpectralSystem a) :
    ∃ μ, WideTrace a μ ∧ (lift.{w+1} μ < #{ν // FirstAtom a μ ν} ∨ JointTraceJump a μ) :=
  spectral_joint_jump hr hp (fun h => bad h.2)

/-- The incidence count is on least isolation levels, not on all
labels at or above a given cardinal. -/
example (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i)
    (sep : RankBound {ν | Possible a ν})
    (width : ∀ μ ∈ FixedFrontier a, #{ν // RemoteLevel a μ ν} ≤ lift.{w+1} μ) :
    ∃ C, SpectralSystem a (fun x : {ν // Possible a ν} => x.val) C :=
  spectral_of_remote_levels hr hp sep width

/-- The smaller closed base δ may vary with ξ; it represents the
whole first cohort at μ with the same completeness cf δ. -/
example (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i)
    (bad : ¬HasSpectralSystem a) :
    ∃ μ, FactorLimit a μ ∧ μ.IsSingular ∧ ℵ_ μ.ord = μ ∧
      lift.{w+1} μ < #{ν // FirstTrace a μ ν} ∧
      ∀ ξ < μ, ∃ δ, ξ < δ ∧ TraceCore a μ δ ∧ ℵ_ δ.ord = δ ∧
        ℵ_ (μ.ord + (Order.succ μ).ord) ≤
          ppGammaStrict δ (Order.succ δ.ord.cof) δ.ord.cof :=
  spectral_core_jump hr hp bad

/-- This separate sufficient criterion assumes no global rank bound. -/
example (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i)
    (small : ∀ μ, FactorLimit a μ → ℵ_ μ.ord = μ →
      ∃ ξ < μ, ∀ δ, ξ < δ → δ ≤ μ → δ.IsSingular → ℵ_ δ.ord = δ →
        #I < δ → δ.ord.cof ≤ #I → EventuallyGammaClosed δ (Order.succ #I) ℵ₀ →
          ppGammaStrict δ (Order.succ δ.ord.cof) δ.ord.cof <
            ℵ_ (μ.ord + (Order.succ μ).ord)) :
    ∃ C, SpectralSystem a (fun x : {ν // Possible a ν} => x.val) C :=
  spectral_of_closed_cores hr hp small

/-- Count first origins, not the number of possible axes realizing a rank. -/
example {μ ν : Cardinal.{w}} (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i)
    (sep : RankBound {θ | Possible a θ}) :
    DemandLevel a μ ν ↔ FirstFrechetOrigin a μ ν :=
  demandLevel_iff_first_origin hr hp sep

/-- Only the countable-cofinality frontiers below the countable power
require a separate width hypothesis. -/
example (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i)
    (sep : RankBound {θ | Possible a θ})
    (width : ∀ μ ∈ FixedFrontier a, μ.ord.cof = ℵ₀ → μ < #I ^ ℵ₀ →
      #{ν // FirstFrechetOrigin a μ ν} ≤ lift.{w+1} μ) :
    ∃ C, SpectralSystem a (fun x : {ν // Possible a ν} => x.val) C :=
  spectral_of_first_origins hr hp sep width

/-- If there are no such frontiers, no first-origin counts are needed. -/
example (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i)
    (sep : RankBound {θ | Possible a θ})
    (bound : ∀ μ ∈ FixedFrontier a, μ.ord.cof = ℵ₀ → #I ^ ℵ₀ ≤ μ) :
    ∃ C, SpectralSystem a (fun x : {ν // Possible a ν} => x.val) C :=
  spectral_of_countable_power hr hp sep bound

end SpectralIncidenceExample

namespace InfinitaryCombinatorics
section TerminalRowUsage
open PCF PcfProject Set Cardinal
universe w

variable {δ μ τ : Cardinal.{w}} {k : Point δ → Cardinal.{w}}
  {C D : Set (Point δ)} {i : Point δ} {U : PcfProject.Ideal (Point δ)}
  {a n : ℕ}

example (v : FullRowsOn k U i a τ) (hn : a ≤ n) :
    ∃ ν ≤ τ, HasTrueCofinality (frame (pairedRow k (fun _ => n)) U) (length ν) ∧
      finStep (omegaStep (k i)) (n + 1) ≤ ν :=
  v.2.2 n hn

example (hf : FiniteRowClub k μ)
    (hm : μ.IsSingular) (hd : δ.IsRegular) (hu : ℵ₀ < δ)
    (hk : ∀ i, δ < k i) (hb : ∀ i, k i < μ)
    (hg : StrictMono k) (hc : ContinuousBelow k)
    (he : ∀ ξ < μ, ∃ i, ξ < k i)
    (hw : ∀ i, pseudopower (omegaStep (k i)) = Order.succ (omegaStep (k i)))
    (hbad : ¬ OmegaOneClub k μ) (hC : PcfProject.Stationary C) :
    ∃ b, PcfProject.Stationary {t ∈ StrictLimitPoints C |
      ∃ V, CutLaw C t V ∧ ∃ ρ, FullRowsOn k V t b ρ} :=
  hf.stationary_full_rows hm hd hu hk hb hg hc he hw hbad hC

example (hf : FiniteRowClub k μ)
    (hm : μ.IsSingular) (hd : δ.IsRegular) (hu : ℵ₀ < δ)
    (hk : ∀ i, δ < k i) (hb : ∀ i, k i < μ)
    (hg : StrictMono k) (hc : ContinuousBelow k)
    (he : ∀ ξ < μ, ∃ i, ξ < k i)
    (hw : ∀ i, pseudopower (omegaStep (k i)) = Order.succ (omegaStep (k i)))
    (hC : PcfProject.Stationary C) (hD : IsClub D)
    (hshort : ∀ i ∈ D, i ∈ StrictLimitPoints C → ∀ V, CutLaw C i V →
      ∀ b : ℕ, ∃ m ≥ b, ∃ ν,
        HasTrueCofinality (frame (pairedRow k (fun _ => m)) V) (length ν) ∧
          ν < finStep (omegaStep (k i)) (m + 1)) : OmegaOneClub k μ :=
  hf.omega_of_recurrent_short_rows hm hd hu hk hb hg hc he hw hC hD hshort

end TerminalRowUsage
end InfinitaryCombinatorics

namespace InfinitaryCombinatorics
section HighContactUsage
open PCF PcfProject Set Cardinal
universe w

variable {δ μ : Cardinal.{w}} {k : Point δ → Cardinal.{w}}
  {C S T : Set (Point δ)} {G : Cardinal.{w} → Set (Point δ × ℕ)}
  {d a : ℕ}

example (p : TracePlateau k μ G S d) (h : CutRowData k μ G C)
    (hc : IsClub C) (hd : δ.IsRegular) (hf : FiniteRowClub k μ)
    (he : ∀ ξ < μ, ∃ i, ξ < k i) (hbad : ¬ OmegaOneClub k μ) :
    ∃ b ≥ d, PcfProject.Stationary {i | Order.cof (Iio i) = ℵ₀ ∧
      ∃ U, CutLaw S i U ∧ ∃ τ, FullRowsOn k U i b τ} :=
  p.countable_full_rows h hc hd hf he hbad

example (v : ClubReservoir S (HighContact k S a)) (ht : T ⊆ S)
    (hs : PcfProject.Stationary T) :
    PcfProject.Stationary {i | ∃ U, U ∈ HighContact k S a i ∧ U.Eventually (· ∈ T)} :=
  v.full T ht hs

example (hf : FiniteRowClub k μ)
    (hm : μ.IsSingular) (hd : δ.IsRegular) (hu : ℵ₀ < δ)
    (hk : ∀ i, δ < k i) (hb : ∀ i, k i < μ)
    (hg : StrictMono k) (hc : ContinuousBelow k)
    (he : ∀ ξ < μ, ∃ i, ξ < k i)
    (hw : ∀ i, pseudopower (omegaStep (k i)) = Order.succ (omegaStep (k i)))
    (hbad : ¬ OmegaOneClub k μ) (hS : PcfProject.Stationary S) :
    ∃ D E B c b, E ⊆ S ∧ CutRowData k μ B D ∧ TracePlateau k μ B E c ∧
      c ≤ b ∧ ClubReservoir E (HighContact k E b) :=
  hf.reservoir hm hd hu hk hb hg hc he hw hbad hS

end HighContactUsage
end InfinitaryCombinatorics

namespace InfinitaryCombinatorics
section SharedCutUsage
open PCF PcfProject Set Cardinal
universe w

variable {δ μ : Cardinal.{w}} {k : Point δ → Cardinal.{w}}
  {E H T Y : Set (Point δ)} {i : Point δ} {a R : ℕ}

example (h : SharedCutFamily k E H a) (ht : T ⊆ H) (hne : T.Nonempty) (hc : T.Countable) :
    ∃ X ⊆ E, X.Countable ∧ T ⊆ StrictLimitPoints X ∧
      ∀ j ∈ T, ∀ U, CutLaw X j U → ∃ τ, FullRowsOn k U j a τ :=
  h T ht hne hc

example (h : OmitsFirstBlock k Y i R) (U : PcfProject.Ideal (Point δ))
    (hu : CutLaw Y i U) (m r : ℕ) (hr : R ≤ r) :
    ¬ HasTrueCofinality (frame (horizontalRow k (m+1)) U) (length (finStep (k i) (r+1))) :=
  h U hu m r hr

example (hf : FiniteRowClub k μ)
    (hm : μ.IsSingular) (hd : δ.IsRegular) (hu : ℵ₀ < δ)
    (hk : ∀ i, δ < k i) (hb : ∀ i, k i < μ)
    (hg : StrictMono k) (hc : ContinuousBelow k)
    (he : ∀ ξ < μ, ∃ i, ξ < k i)
    (hw : ∀ i, pseudopower (omegaStep (k i)) = Order.succ (omegaStep (k i)))
    (hbad : ¬ OmegaOneClub k μ) :
    ∃ C E G, CutRowData k μ G C ∧ PcfProject.Stationary E ∧
      (∀ i ∈ E, (k i).IsSingular ∧ Order.cof (Iio i) = ℵ₀) ∧
      (∃ a H R, PcfProject.Stationary H ∧ SharedCutFamily k E H a ∧
         PcfProject.Stationary {i ∈ H ∩ StrictLimitPoints H |
           Order.cof (Iio i) = ℵ₀ ∧ SharedHighLeaves k G E H i a R}) ∧
      (∃ a R, PcfProject.Stationary {i ∈ StrictLimitPoints E |
        Order.cof (Iio i) = ℵ₀ ∧ SharedOuterLeaves k G E i a R}) :=
  hf.stationary_double_alternatives hm hd hu hk hb hg hc he hw hbad

end SharedCutUsage
end InfinitaryCombinatorics

namespace InfinitaryCombinatorics
section ColumnGapUsage
open PCF PcfProject Set Cardinal
universe w

variable {δ μ τ : Cardinal.{w}} {k p q : Point δ → Cardinal.{w}}
  {C E T D S H : Set (Point δ)} {d b : ℕ} {G : Cardinal.{w} → Set (Point δ × ℕ)}

example (hf : FiniteRowClub k μ)
    (hm : μ.IsSingular) (hd : δ.IsRegular) (hu : ℵ₀ < δ)
    (hk : ∀ i, δ < k i) (hb : ∀ i, k i < μ)
    (hg : StrictMono k) (hc : ContinuousBelow k)
    (he : ∀ ξ < μ, ∃ i, ξ < k i)
    (hw : ∀ i, pseudopower (omegaStep (k i)) = Order.succ (omegaStep (k i)))
    (hS : PcfProject.Stationary S) (hD : IsClub D)
    (hcov : ∀ i ∈ D, Order.cof (Iio i) = ℵ₀ → i ∈ StrictLimitPoints S →
      ∀ a, 0 < a → PanelCover k S i a) :
    OmegaOneClub k μ :=
  hf.omega_of_panel_cover hm hd hu hk hb hg hc he hw hS hD hcov

example (hf : FiniteRowClub k μ)
    (hm : μ.IsSingular) (hd : δ.IsRegular) (hu : ℵ₀ < δ)
    (hk : ∀ i, δ < k i) (hb : ∀ i, k i < μ)
    (hg : StrictMono k) (hc : ContinuousBelow k)
    (he : ∀ ξ < μ, ∃ i, ξ < k i)
    (hw : ∀ i, pseudopower (omegaStep (k i)) = Order.succ (omegaStep (k i)))
    (hbad : ¬ OmegaOneClub k μ) :
    CutSelfReturn (allLateCuts k) hd hu ∨
      ∃ C G E T D d b p q, CutRowData k μ G C ∧ TerminalColumnPair k μ G E T D d b p q :=
  hf.pair_alternatives hm hd hu hk hb hg hc he hw hbad

example (z : TerminalColumnPair k μ G E T D d b p q)
    (h : CutRowData k μ G C) (hd : δ.IsRegular) (he : ∀ ξ < μ, ∃ i, ξ < k i)
    (hs : S ⊆ E) (hS : PcfProject.Stationary S)
    (ht : H ⊆ T) (hH : PcfProject.Stationary H) (N : ℕ) :
    ∃ A ⊆ S ∩ D, ∃ B ⊆ H ∩ D, PcfProject.Stationary A ∧ PcfProject.Stationary B ∧
      ∃ a ≥ N, 0 < a ∧ d ≤ a ∧ b ≤ a ∧
        ColumnGap k G A T D a p ∧ ColumnGap k G B E D a q ∧
        MenuApart k A T a b μ ∧ MenuApart k B E a d μ ∧ MenuApart k A B a a μ :=
  z.strong h hd he hs hS ht hH N

example (z : TerminalColumnPair k μ G E T D d b p q)
    (h : CutRowData k μ G C) (he : ∀ ξ < μ, ∃ i, ξ < k i) (hl : τ < μ)
    (ht : OnSupport p D τ) : ¬ OnSupport q D τ :=
  z.disjoint h he hl ht

end ColumnGapUsage
end InfinitaryCombinatorics

namespace InfinitaryCombinatorics
section ReversalUsage
open PCF PcfProject Set Cardinal
universe w

variable {δ μ : Cardinal.{w}} {k : Point δ → Cardinal.{w}}

example (hf : FiniteRowClub k μ)
    (hm : μ.IsSingular) (hd : δ.IsRegular) (hu : ℵ₀ < δ)
    (hk : ∀ i, δ < k i) (hb : ∀ i, k i < μ)
    (hg : StrictMono k) (hc : ContinuousBelow k)
    (he : ∀ ξ < μ, ∃ i, ξ < k i)
    (hw : ∀ i, pseudopower (omegaStep (k i)) = Order.succ (omegaStep (k i)))
    (hbad : ¬ OmegaOneClub k μ) :
    CutSelfReturn (allLateCuts k) hd hu ∨
      ∃ C E G d T D a W s, CutRowData k μ G C ∧ TracePlateau k μ G E d ∧
        ReversalSystem k μ E T D a W s :=
  hf.reversal_alternatives hm hd hu hk hb hg hc he hw hbad

example (hf : FiniteRowClub k μ)
    (hm : μ.IsSingular) (hd : δ.IsRegular) (hu : ℵ₀ < δ)
    (hk : ∀ i, δ < k i) (hb : ∀ i, k i < μ)
    (hg : StrictMono k) (hc : ContinuousBelow k)
    (he : ∀ ξ < μ, ∃ i, ξ < k i)
    (hw : ∀ i, pseudopower (omegaStep (k i)) = Order.succ (omegaStep (k i)))
    (hbad : ¬ OmegaOneClub k μ) :
    CutSelfReturn (allLateCuts k) hd hu ∨
      ∃ E T, PcfProject.Stationary E ∧ PcfProject.Stationary T ∧
        ∀ S ⊆ T, PcfProject.Stationary S → PcfProject.Stationary (ForkSites k E S) :=
  hf.fork_alternatives hm hd hu hk hb hg hc he hw hbad

end ReversalUsage
end InfinitaryCombinatorics

namespace InfinitaryCombinatorics.PCF
section OwnerMenuUsage
open PcfProject Set Cardinal
universe w

variable {δ μ τ : Cardinal.{w}} {k : Point δ → Cardinal.{w}}
  {C E T X Y Z V : Set (Point δ)} {J : PcfProject.Ideal (Point δ)}
  {G : Cardinal.{w} → Set (Point δ × ℕ)} {a R N : ℕ}
  {i : Point δ} {e : ℕ → Point δ} {x : Point δ → ℕ → Point δ}
  {q : Point δ → Point δ} {b c : ℕ → Cardinal.{w}}
  {L : ℕ → Point δ → Cardinal.{w}} {z : ℕ × ℕ → Prop}
  {r : ℕ → ℕ} {h t u : Point δ → ℕ} {g : ℕ → Point δ → Ordinal.{w}}
  {d : ℕ → ProfileRequest k e x L c a R} {M : Set ℕ}
  {η : ℕ → Point δ → Cardinal.{w}}
  {F : Cardinal.{w} → Set ((Point δ × ℕ) ⊕ (Point δ × ℕ))}

example (w : SharedCutWitness k G E T X Y i a R e x q L b c z)
    (h : CutRowData k μ G C) (hi : Order.IsSuccLimit i)
    (d : ℕ → ProfileRequest k e x L c a R) :
    ∃ g, (∀ m, (d m).Hit i q (g m)) ∧
      FloorProfiles k i (((Ideal.finiteSet ℕ).pushforward e).fubini (innerCutLaw x))
        (fun m => (d m).rank) g ∧
      ∃ Z u, ProfileRectangle k i Y Z e x q u (fun m => (d m).rank) g :=
  w.profile_rectangle h hi d

example (w : OwnerBands i d g η Z q h u)
    (hw : SharedCutWitness k G E T X Y i a R e x q L b c z)
    (v : ProfileRectangle k i Y Z e x q h (fun m => (d m).rank) g)
    (hj : J.IsProper) (he : ((Ideal.finiteSet ℕ).pushforward e).Le J)
    (ht : J.Eventually fun j => t j ≤ u j) :
    HasTrueCofinality (frame (fun j => η (t j) j) J) (length τ) ↔
      FloorReading (k i) J (fun j => (d (t j)).rank) τ :=
  w.read hw v hj he ht

example (w : SharedCutWitness k G E T X Y i a R e x q L b c z)
    (h₀ : CutRowData k μ G C) (hi : Order.IsSuccLimit i)
    (d : ℕ → ProfileRequest k e x L c a R) :
    ∃ g Z H η u V t F N, (∀ m, (d m).Hit i q (g m)) ∧
      ProfileRectangle k i Y Z e x q H (fun m => (d m).rank) g ∧
      OwnerBands i d g η Z q H u ∧
      WholeMenu k i a g (fun m => (d m).rank) e x q Y Z u V t F N :=
  w.whole_menu h₀ hi d

example (w : WholeMenu k i a g r e x q Y Z u V t F N) (M : Set ℕ) (hχ : k i < τ) :
    OnSupport (menuData k g) (menuSupport (menuPacket V q t) M) τ ↔
      (∃ m ∈ M, τ = finStep (k i) (r m+1)) ∨
      (τ = Order.succ (omegaStep (k i)) ∧ ∀ n, ∃ m ∈ M, n < r m) :=
  w.profiles M hχ

example (w : WholeMenu k i a g r e x q Y Z u V t F N)
    (hχ : k i < τ) (ht : OnSupport (menuData k g) (menuSupport (menuPacket V q t) M) τ) :
    ¬OnSupport (menuData k g) (menuOriginals V q t a) τ :=
  w.global_disjoint hχ ht

end OwnerMenuUsage
end InfinitaryCombinatorics.PCF

namespace InfinitaryCombinatorics.PCF.OriginalLawAudit
open Cardinal Set PcfProject
universe u

-- Explicit source, final segments and strict comparisons; no CutLaw or
-- StationaryProjection premise, no mention of a model-specific small law.
example {δ τ : Cardinal.{u}} [Nonempty (Point δ)]
    {a : Point δ → Cardinal.{u}} {F : Point τ → Section a}
    (hδ : ℵ₀ < δ) (hτ : τ.IsRegular) (hδτ : δ < τ)
    (hr : ∀ i, (a i).IsRegular) (ha : ∀ i, δ < a i)
    (inc : ∀ ⦃x y : Point τ⦄, x < y → ∃ b, ∀ j, b < j → F x j < F y j)
    (cof : ∀ g : Section a, ∃ α b, ∀ j, b < j → g j < F α j) :
    ∃ e : Point δ, ∀ i > e, ∀ S : Set (Point δ), ∀ U : Ideal (Point δ),
      U.IsUltrafilterDual → U.Eventually (· ∈ (S ∩ Iio i : Set (Point δ))) →
      (∀ j < i, U.Eventually fun t => j < t) →
      ∀ ν, HasTrueCofinality (frame a U) (length ν) →
      ∀ D : Set (Point τ), IsClub D →
        (ν = τ ↔ ∀ c : Point τ, ∃ g : Section a, ∀ α ∈ D, α < c →
          U.Eventually fun j => F α j < g j) ∧
        (∀ ζ : Cardinal.{u}, ν < ζ ↔ ∃ A : Set (Point τ), A ⊆ D ∧ #A < ζ ∧
          ∀ α ∈ D, ∃ β ∈ A, U.Eventually fun j => F α j ≤ F β j) := by
  have q : RowScale (stationBounded (id : Point δ → Point δ)) F := by
    refine ⟨fun _ _ h => stationBounded.eventually_iff.mpr (inc h),fun g => ?_⟩
    obtain ⟨α,b,h⟩ := cof g
    exact ⟨α,stationBounded.eventually_iff.mpr ⟨b,h⟩⟩
  obtain ⟨e,p⟩ := q.stationary_projection hδ.le hτ hδτ hr ha
  refine ⟨e,fun i he S U hU hS htail ν ht D hD => ?_⟩
  have hc : CutLaw S i U := ⟨hU,hS,htail⟩
  exact ⟨p.cut_eq_length_iff he hc hD hτ ht,fun ζ => p.cut_low_iff_sparse_indices he hc hD ht ζ⟩

-- In the sufficient late-row criterion, small preassigned index covers
-- suffice, without an external section family and without changing U.
example {J : Type u} {τ ζ : Cardinal.{u}}
    {a : J → Cardinal.{u}} {F : Point τ → Section a} {U : Ideal J}
    {A D : Set (Point τ)} (hA : #A < ζ) (hD : IsClub D)
    (h : ∀ α ∈ D, ∃ β ∈ A, U.Eventually fun j => F α j ≤ F β j) :
    NarrowClubCaps F U ζ := by
  refine ⟨F '' A,(mk_image_le.trans_lt hA),D,hD,fun α hα => ?_⟩
  obtain ⟨β,hβ,hc⟩ := h α hα
  exact ⟨F β,mem_image_of_mem _ hβ,hc⟩

end InfinitaryCombinatorics.PCF.OriginalLawAudit

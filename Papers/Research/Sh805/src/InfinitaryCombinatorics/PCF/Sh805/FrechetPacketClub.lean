import InfinitaryCombinatorics.PCF.Sh805.StrictGraphClub

/-!
# A two-sided spectral test on a prescribed ideal

Concentrating on an upper generator and avoiding every lower
generator in the relevant support gives bounds for *each*
ultrafilter extension. In the collapsed interval the original
ideal itself carries a true scale.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {I : Type u} {a : I → Cardinal.{u}} {K : Ideal I}
  {σ τ : Cardinal.{u}} {E : Set I} {B : Cardinal.{u} → Set I}

/-- A spectral interval, with a genuine true cofinality required
on the original ideal whenever the two endpoints coincide. -/
def SpectralTrace (a : I → Cardinal.{u}) (K : Ideal I) (σ τ : Cardinal.{u}) : Prop :=
  (∀ V : Ideal I, V.IsUltrafilterDual → K.Le V →
    ∀ ν, HasTrueCofinality (frame a V) (length ν) → σ ≤ ν ∧ ν ≤ τ) ∧
  (σ = τ → HasTrueCofinality (frame a K) (length τ))

theorem spectralTrace_of_tests (hr : ∀ i, (a i).IsRegular)
    (hp : ∀ i, #I < a i) (hB : ∀ ν, Generates a ν (B ν))
    (hk : K.IsProper) (he : K.Eventually (· ∈ E))
    (ht : K.Eventually (· ∈ (B τ)))
    (hl : ∀ ν < σ, OnSupport a E ν → K.Small (· ∈ (B ν))) :
    SpectralTrace a K σ τ := by
  have hb (V : Ideal I) (hv : V.IsUltrafilterDual) (hle : K.Le V) (ν)
      (htcf : HasTrueCofinality (frame a V) (length ν)) : σ ≤ ν ∧ ν ≤ τ := by
    have hne {A : Set I} (h : K.Eventually (· ∈ A)) : ¬ V.Small (· ∈ A) :=
      fun hs => (hv.small_iff_not_eventually (· ∈ A)).mp hs (hle _ h)
    refine ⟨le_of_not_gt fun h => ?_, Order.lt_succ_iff.mp
      ((cofBelow_iff a htcf _).mp ((hB τ).small V hv (hne ht)))⟩
    exact ultra_generator hr hp (hB ν) hv htcf
      (hle _ (hl ν h ⟨V,hv,hne he,htcf⟩))
  refine ⟨hb,fun h => ((hB τ).tcf_of_eventually hr hp hk ?_ ht).2⟩
  intro A ha
  by_contra hn
  obtain ⟨V,hv,hle,hA⟩ := (SetIdeal.positive_iff_ultra K {i | A i}).mp hn
  obtain ⟨ν,_,hν⟩ := ultra_tcf_indexed hr hv
  exact ((cofBelow_iff a hν τ).mp
    (ha V hv (fun hs => (hv.small_iff_not_eventually A).mp hs hA))).not_ge
      (h.symm.le.trans (hb V hv hle ν hν).1)

end InfinitaryCombinatorics.PCF

/-!
# Simultaneous Fréchet traces of countably many products

The horizontal ultrafilter and the cofinalities are given.
For each product count only the realized labels *strictly below*
the selected lower endpoint. All products are traced on one
strictly increasing sequence, in any prescribed large set.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u v
variable {I : Type u} [LinearOrder I] [WellFoundedLT I]
  {U : Ideal I} {E : Set I} {X : Type v} [Countable X]
  {a : X → I → Cardinal.{u}} {B : X → Cardinal.{u} → Set I}
  {l b : X → Cardinal.{u}}

/-- An exact trace for each product with countable lower spectrum,
and the prescribed two-sided estimate for the remaining ones. -/
theorem synchronized_frechet_trace (hr : ∀ x i, (a x i).IsRegular)
    (hp : ∀ x i, #I < a x i) (hB : ∀ x ν, Generates (a x) ν (B x ν))
    (hu : U.IsUltrafilterDual) (hne : ∀ i, U ≠ Ideal.excludePoint i)
    (he : U.Eventually (· ∈ E))
    (ht : ∀ x, HasTrueCofinality (frame (a x) U) (length (b x)))
    (hle : ∀ x, l x ≤ b x)
    (hc : ∀ x, {ν | ν < l x ∧ OnSupport (a x) E ν}.Countable) :
    ∃ e : ℕ → I, StrictMono e ∧ (∀ m, e m ∈ E) ∧
      ∀ x, SpectralTrace (a x) ((Ideal.finiteSet ℕ).pushforward e) (l x) (b x) := by
  classical
  let R (x : X) := {ν | ν < l x ∧ OnSupport (a x) E ν}
  letI : ∀ x, Countable (R x) := fun x => (hc x).to_subtype
  let Y := X ⊕ (Σ x, R x)
  let P : Y → I → Prop := Sum.elim (fun x => (· ∈ B x (b x)))
    (fun z i => i ∉ B z.1 z.2.val)
  have hP : ∀ y, U.Eventually (P y) := by
    rintro (x|⟨x,ν,hν,_⟩)
    · exact (hu.small_or_compl_small _).resolve_left
        (ultra_generator (hr x) (hp x) (hB x _) hu (ht x))
    · have h := positive_threshold (a x) hu (ht x)
        (Order.succ_le_of_lt (hν.trans_le (hle x))) _ (hB x ν).small
      exact U.subset_small h fun _ hi => not_not.mp hi
  obtain ⟨e,hm,hE,hp'⟩ := increasing_trace hu hne he P hP
  let K := (Ideal.finiteSet ℕ).pushforward e
  have hk : K.IsProper := Ideal.finiteSet_isProper.pushforward _
  have he' : K.Eventually (· ∈ E) := (Ideal.finiteSet ℕ).eventually_of_forall hE
  refine ⟨e,hm,hE,fun x => spectralTrace_of_tests (hr x) (hp x) (hB x)
    hk he' (hp' (.inl x)) ?_⟩
  intro ν hν hs
  have hh : K.Eventually (fun i => i ∉ B x ν) := hp' (.inr ⟨x,ν,hν,hs⟩)
  exact K.subset_small hh fun _ hi hn => hn hi

end InfinitaryCombinatorics.PCF

/-!
# All lower labels on a countable initial segment

The first missing terminal label is taken on the chosen club.
The hypotheses bound only the spectra *below* the ambient singular
cardinal: a fixed row with larger true cofinality is not tacitly
dropped from the argument.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {δ μ τ ρ : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {E : Set (Point δ)}

/-- Cap only cofinalities at or above the ambient cutoff.
The fallback value ρ can be chosen arbitrarily below μ. -/
noncomputable def horizontalFloor (μ ρ b : Cardinal.{u}) : Cardinal.{u} :=
  if b < μ then b else ρ

theorem horizontal_countable (hd : δ = Order.succ ℵ₀)
    (hg : StrictMono k) (he : ∀ ξ < μ, ∃ i, ξ < k i)
    (ht : τ < μ) (hl : ∀ ν < τ, OnSupport (horizontalRow k 0) E ν →
      ν ∈ range (horizontalRow k 0))
    (hf : ∀ n : ℕ, ∀ ν < μ, OnSupport (horizontalRow k (n+1)) E ν →
      ν ∈ range (horizontalRow k (n+1)))
    (hρ : ρ < μ) {b : ℕ → Cardinal.{u}} (hb : b 0 = τ) (n : ℕ) :
    {ν | ν < horizontalFloor μ ρ (b n) ∧ OnSupport (horizontalRow k n) E ν}.Countable := by
  have hlt : horizontalFloor μ ρ (b n) < μ := by
    unfold horizontalFloor
    split
    · assumption
    exact hρ
  obtain ⟨t,ht'⟩ := he _ hlt
  have htc : (Iio t).Countable := le_aleph0_iff_set_countable.mp
    (Order.le_of_lt_succ ((initial_small t).trans_eq hd))
  apply (htc.image (horizontalRow k n)).mono
  rintro ν ⟨hν,h⟩
  have hin : ν ∈ range (horizontalRow k n) := by
    cases n with
    | zero =>
      rw [hb,horizontalFloor,if_pos ht] at hν
      exact hl ν hν h
    | succ n => exact hf n ν (hν.trans hlt) h
  obtain ⟨i,rfl⟩ := hin
  exact ⟨i,hg.lt_iff_lt.mp ((base_lt_horizontalRow k n i).trans (hν.trans ht')),rfl⟩

end InfinitaryCombinatorics.PCF

/-!
# A single ladder preserving the actual horizontal cofinalities

At the first uncountable length we can preserve every horizontal
label below μ at once. Each such label is exact modulo finite on
the new ladder; the original ultrafilter need not live on it.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {δ μ τ : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {E : Set (Point δ)} {U : Ideal (Point δ)}
  {B : Cardinal.{u} → Set (Point δ × ℕ)}

/-- One ladder, all rows and an arbitrarily prescribed large
neighborhood. Every original label can be retained as the upper
endpoint, even for rows outside the controlled range. -/
theorem horizontal_ladder (hd : δ = Order.succ ℵ₀)
    (hg : StrictMono k) (he : ∀ ξ < μ, ∃ i, ξ < k i)
    (hk : ∀ i, ℵ₀ ≤ k i) (hp : ∀ i, #(Point δ) < k i)
    (hB : JechSystem (rowArray k) B)
    (ht : τ < μ) (hn : τ ∉ range (horizontalRow k 0))
    (hl : ∀ ν < τ, OnSupport (horizontalRow k 0) E ν →
      ν ∈ range (horizontalRow k 0))
    (hf : ∀ n : ℕ, ∀ ν < μ, OnSupport (horizontalRow k (n+1)) E ν →
      ν ∈ range (horizontalRow k (n+1)))
    (hu : U.IsUltrafilterDual) (hE : U.Eventually (· ∈ E))
    (hτ : HasTrueCofinality (frame (horizontalRow k 0) U) (length τ)) :
    ∃ b : ℕ → Cardinal.{u}, b 0 = τ ∧
      (∀ n, HasTrueCofinality (frame (horizontalRow k n) U) (length (b n))) ∧
      ∀ ρ < μ, ∀ Z : Set (Point δ), U.Eventually (· ∈ Z) →
        ∃ e : ℕ → Point δ, StrictMono e ∧ (∀ m, e m ∈ E ∩ Z) ∧
          ∀ n, SpectralTrace (horizontalRow k n) ((Ideal.finiteSet ℕ).pushforward e)
            (horizontalFloor μ ρ (b n)) (b n) := by
  have hr (n i) : (horizontalRow k n i).IsRegular := rowArray_regular hk _
  have hprog (n i) : #(Point δ) < horizontalRow k n i :=
    (hp i).trans (base_lt_horizontalRow k n i)
  have hne (i) : U ≠ Ideal.excludePoint i := by
    rintro rfl
    exact hn ⟨i,unique_tcf _ (principal_tcf _ (hr 0) i) hτ⟩
  choose b hreg htcf using fun n => ultra_tcf_indexed (hr n) hu
  have hb : b 0 = τ := unique_tcf _ (htcf 0) hτ
  refine ⟨b,hb,htcf,fun ρ hρ Z hZ => ?_⟩
  let B' (n : ℕ) (ν : Cardinal.{u}) := (fun i => (i,n)) ⁻¹' B ν
  have hG (n ν) : Generates (horizontalRow k n) ν (B' n ν) :=
    (hB.generates ν).comap (fun i => (i,n)) (rowArray_regular hk) (hprog n)
  have hle (n) : horizontalFloor μ ρ (b n) ≤ b n := by
    unfold horizontalFloor
    split
    · exact le_rfl
    next h => exact hρ.le.trans (le_of_not_gt h)
  apply synchronized_frechet_trace hr hprog hG hu hne (U.eventually_and hE hZ) htcf hle
  intro n
  apply (horizontal_countable hd hg he ht hl hf hρ hb n).mono
  exact fun _ h => ⟨h.1,h.2.mono inter_subset_left⟩

end InfinitaryCombinatorics.PCF

/-!
# Strict graph interpolation on a synchronized ladder

Its Fréchet trace supplies the terminal ultrafilter needed for
interpolation. The resulting graph ultrafilter still extends that
same trace, so it respects *every* horizontal spectral interval.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {δ μ τ ρ : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {E : Set (Point δ)} {e : ℕ → Point δ} {b : ℕ → Cardinal.{u}}
  {B : Cardinal.{u} → Set (Point δ × ℕ)}
  {F : ℕ → Set (Point δ)} {p : Point δ → ℕ → Point δ}

/-- The bounds for the fixed rows and the exact value for the
moving rows hold simultaneously over the same choice of D. -/
theorem FinitePacketMap.synchronized_graph (h : FinitePacketMap k E τ B F p)
    (hk : ∀ i, ℵ₀ ≤ k i) (hp : ∀ i, #(Point δ) < k i)
    (hw : ∀ i, pseudopower (omegaStep (k i)) = Order.succ (omegaStep (k i)))
    (hB : JechSystem (rowArray k) B) (ht : τ < μ) (hn : τ ∉ range (horizontalRow k 0))
    (hb : b 0 = τ) (hi : StrictMono e) (hE : ∀ m, e m ∈ E)
    (hs : ∀ n, SpectralTrace (horizontalRow k n) ((Ideal.finiteSet ℕ).pushforward e)
      (horizontalFloor μ ρ (b n)) (b n))
    (L : ℕ → Set ℕ) (hl : ∀ m, IsCofinal (L m)) :
    ∃ (g : ℕ → ℕ) (D : Ideal ℕ), StrictMono g ∧ (∀ n, g n ∈ L n) ∧
      D.IsUltrafilterDual ∧ (Ideal.finiteSet ℕ).Le D ∧
      SinglePacketGraph k F p (D.pushforward e) (L ∘ Function.invFun e) τ
        (g ∘ Function.invFun e) ∧
      ∀ n ν, HasTrueCofinality (frame (horizontalRow k n) (D.pushforward e)) (length ν) →
        horizontalFloor μ ρ (b n) ≤ ν ∧ ν ≤ b n := by
  let K := (Ideal.finiteSet ℕ).pushforward e
  have hk' : K.IsProper := Ideal.finiteSet_isProper.pushforward _
  obtain ⟨V,hv,hle⟩ := exists_ultrafilterDual_ideal_extending _ hk'
  have he : V.Eventually (· ∈ E) := hle _ ((Ideal.finiteSet ℕ).eventually_of_forall hE)
  have hre : V.Eventually (· ∈ (range e)) :=
    hle _ (show K.Eventually (· ∈ (range e)) from
      (Ideal.finiteSet ℕ).eventually_of_forall fun m => ⟨m,rfl⟩)
  obtain ⟨ν,_,hν⟩ := ultra_tcf_indexed
    (show ∀ i, (horizontalRow k 0 i).IsRegular from fun i => rowArray_regular hk _) hv
  have hν' := (hs 0).1 V hv hle ν hν
  rw [hb,horizontalFloor,if_pos ht] at hν'
  have heq := le_antisymm hν'.2 hν'.1
  rw [heq] at hν
  obtain ⟨g,D,hg,hm,hd,hfree,_,hgraph⟩ := h.ladder_graph hk hp hw hB hv he hν hn
    e hi.injective hre L hl
  have hd' : (Ideal.finiteSet ℕ).Le D := by
    intro A ha
    obtain ⟨m,hm⟩ := ((Ideal.finiteSet_small_iff A).mp ha).exists_le
    exact D.subset_small (hfree m) fun n hA => (hm n hA).not_gt
  exact ⟨g,D,hg,hm,hd,hd',hgraph,fun n =>
    (hs n).1 _ (hd.pushforward _) (Ideal.pushforward_mono hd' e)⟩

end InfinitaryCombinatorics.PCF

/-!
# One ladder for all fixed rows and strictly increasing mixed rows

A necessary consequence of failure in Gitik–Schindler–Shelah,
Sh:805, Theorem 2.7. This does not assume or infer true cofinalities
modulo bounded sets on all initial segments of a prescribed club.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {δ μ : Cardinal.{u}} {k : Point δ → Cardinal.{u}}

/-- At length ω₁ the first missing label gives a single increasing
ladder with genuine Fréchet values at *all* fixed rows below μ and
a simultaneous strict graph through arbitrary height menus. -/
theorem FiniteRowClub.synchronized_ladder_of_failure (hf : FiniteRowClub k μ)
    (hδ : δ = Order.succ ℵ₀) (hd : δ.IsRegular) (hu : ℵ₀ < δ) (hk : ∀ i, δ < k i)
    (hg : StrictMono k) (he : ∀ ξ < μ, ∃ i, ξ < k i)
    (hw : ∀ i, pseudopower (omegaStep (k i)) = Order.succ (omegaStep (k i)))
    (hbad : ¬ OmegaOneClub k μ) {A : Set (Point δ)} (hA : IsClub A) :
    ∃ E ⊆ A, IsClub E ∧ ∃ τ < μ,
      OnSupport (horizontalRow k 0) E τ ∧ τ ∉ range (horizontalRow k 0) ∧
      (∀ ν < τ, OnSupport (horizontalRow k 0) E ν → ν ∈ range (horizontalRow k 0)) ∧
      ∃ B F p, JechSystem (rowArray k) B ∧ FinitePacketMap k E τ B F p ∧
        ∀ U : Ideal (Point δ), U.IsUltrafilterDual → U.Eventually (· ∈ E) →
          HasTrueCofinality (frame (horizontalRow k 0) U) (length τ) →
          ∃ b : ℕ → Cardinal.{u}, b 0 = τ ∧
            (∀ n, HasTrueCofinality (frame (horizontalRow k n) U) (length (b n))) ∧
            ∀ ρ < μ, ∀ Z : Set (Point δ), U.Eventually (· ∈ Z) →
              ∃ e : ℕ → Point δ, StrictMono e ∧ (∀ m, e m ∈ E ∩ Z) ∧
                (∀ n, SpectralTrace (horizontalRow k n) ((Ideal.finiteSet ℕ).pushforward e)
                  (horizontalFloor μ ρ (b n)) (b n)) ∧
                ∀ L : ℕ → Set ℕ, (∀ m, IsCofinal (L m)) →
                  ∃ (g : ℕ → ℕ) (D : Ideal ℕ), StrictMono g ∧ (∀ n, g n ∈ L n) ∧
                    D.IsUltrafilterDual ∧ (Ideal.finiteSet ℕ).Le D ∧
                    SinglePacketGraph k F p (D.pushforward e) (L ∘ Function.invFun e) τ
                      (g ∘ Function.invFun e) ∧
                    ∀ n ν, HasTrueCofinality (frame (horizontalRow k n)
                      (D.pushforward e)) (length ν) →
                      horizontalFloor μ ρ (b n) ≤ ν ∧ ν ≤ b n := by
  classical
  letI := Cardinal.noMaxOrder hd.aleph0_le
  letI := point_nonempty hd
  have hco : Order.cof (Point δ) = δ := (Ordinal.cof_toType _).trans hd.cof_ord
  have hcf := hco.trans_ne hu.ne'
  have hω : Cardinal.lift.{u,0} (#ℕ) < Cardinal.lift.{0,u} (Order.cof (Point δ)) := by
    simpa only [mk_nat,lift_aleph0,hco] using
      (Cardinal.lift_lt.mpr hu : Cardinal.lift.{0,u} ℵ₀ < Cardinal.lift.{0,u} δ)
  have hf' := hf
  choose C hC hrow using hf'
  let E := A ∩ ⋂ n, C n
  have hE : IsClub E := hA.inter hcf (IsClub.iInter hcf hω hC)
  let T := {ν | ν < μ ∧ OnSupport (horizontalRow k 0) E ν ∧ ν ∉ range (horizontalRow k 0)}
  have hx : T.Nonempty := by
    by_contra hn
    exact hbad ⟨E,hE,fun ν hν hs => Classical.byContradiction fun h => hn ⟨ν,hν,hs,h⟩⟩
  obtain ⟨τ,⟨ht,hactual,hn⟩,hmin⟩ := wellFounded_lt.has_min T hx
  have hl (ν) (hν : ν < τ) (hs : OnSupport (horizontalRow k 0) E ν) :
      ν ∈ range (horizontalRow k 0) :=
    Classical.byContradiction fun h => hmin ν ⟨hν.trans ht,hs,h⟩ hν
  have hrf (n) (ν) (hν : ν < μ) (hs : OnSupport (horizontalRow k (n+1)) E ν) :
      ν ∈ range (horizontalRow k (n+1)) :=
    hrow n ν hν (hs.mono (fun _ hi => mem_iInter.mp hi.2 n))
  have h0 (i) := (hu.trans (hk i)).le
  have hp (i) := (mk_ord_toType δ).trans_lt (hk i)
  obtain ⟨B,hB⟩ := jech_9_5 (rowArray_regular h0) (rowArray_progressive h0 hp)
  obtain ⟨F,p,hm⟩ := finitePacketMap_exists h0 hp hw hB ht (C := E) hrf
  refine ⟨E,inter_subset_left,hE,τ,ht,hactual,hn,hl,B,F,p,hB,hm,?_⟩
  intro U hu' hE' hτ
  obtain ⟨b,hb,htcf,hseq⟩ := horizontal_ladder hδ hg he h0 hp hB ht hn hl hrf hu' hE' hτ
  refine ⟨b,hb,htcf,fun ρ hρ Z hZ => ?_⟩
  obtain ⟨e,hi,hz,hs⟩ := hseq ρ hρ Z hZ
  exact ⟨e,hi,hz,hs,hm.synchronized_graph h0 hp hw hB ht hn hb hi (fun m => (hz m).1) hs⟩

end InfinitaryCombinatorics.PCF

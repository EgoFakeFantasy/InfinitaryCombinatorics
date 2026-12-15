import InfinitaryCombinatorics.PCF.FrechetPacketLift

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
        ∀ U : Ideal (Point δ), U.IsUltrafilterDual → U.Eventually E →
          HasTrueCofinality (frame (horizontalRow k 0) U) (length τ) →
          ∃ b : ℕ → Cardinal.{u}, b 0 = τ ∧
            (∀ n, HasTrueCofinality (frame (horizontalRow k n) U) (length (b n))) ∧
            ∀ ρ < μ, ∀ Z : Set (Point δ), U.Eventually Z →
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

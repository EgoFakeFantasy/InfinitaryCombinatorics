import InfinitaryCombinatorics.PCF.StationaryFullRows

/-!
# A single tail ultrafilter sees every sufficiently high row jump

A necessary condition for failure of the positive finite-row
transfer in Gitik–Schindler–Shelah, Theorem 2.7. The original
input stationary set is arbitrary. A uniform height works on
stationarily many cuts; the law itself is chosen at each cut.
This is not a proof that the obstruction is impossible.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i j ε : Point δ} {C E T : Set (Point δ)} {U : Ideal (Point δ)}
  {B : Cardinal.{u} → Set (Point δ × ℕ)} {d m n w : ℕ}
  {S : ℕ → Set (Point δ)} {p q : ℕ → ℕ} {A R D X : Set (Point δ)} {γ : Cardinal.{u}}

theorem FiniteRowClub.stationary_full_rows (hf : FiniteRowClub k μ)
    (hm : μ.IsSingular) (hd : δ.IsRegular) (hu : ℵ₀ < δ)
    (hk : ∀ i, δ < k i) (hb : ∀ i, k i < μ)
    (hg : StrictMono k) (hc : ContinuousBelow k)
    (he : ∀ ξ < μ, ∃ i, ξ < k i)
    (hw : ∀ i, pseudopower (omegaStep (k i)) = Order.succ (omegaStep (k i)))
    (hbad : ¬ OmegaOneClub k μ) (hC : PcfProject.Stationary C) :
    ∃ a, PcfProject.Stationary {i ∈ StrictLimitPoints C |
      ∃ U, CutLaw C i U ∧ ∃ τ, FullRowsOn k U i a τ} := by
  have h0 (t) := (hu.trans (hk t)).le
  have hp (t) := (mk_ord_toType δ).trans_lt (hk t)
  obtain ⟨F,hF⟩ := jech_9_5 (rowArray_regular h0) (rowArray_progressive h0 hp)
  obtain ⟨Y,hY,r,hy⟩ := hf.trace_plateau hd hu hk hg hc hw hF hC
  obtain ⟨_,_,a,_,hs⟩ := hy.stationary_full_rows hf hm hd hu hk hb hg hc he hw hF hbad
  refine ⟨a,stationary_mono ?_ hs⟩
  rintro i ⟨hi,_,_,W,hW,_,hτ⟩
  exact ⟨strictLimitPoints_mono hY hi,W,hW.enlarge hY,hτ⟩

theorem FiniteRowClub.omega_of_recurrent_short_rows (hf : FiniteRowClub k μ)
    (hm : μ.IsSingular) (hd : δ.IsRegular) (hu : ℵ₀ < δ)
    (hk : ∀ i, δ < k i) (hb : ∀ i, k i < μ)
    (hg : StrictMono k) (hc : ContinuousBelow k)
    (he : ∀ ξ < μ, ∃ i, ξ < k i)
    (hw : ∀ i, pseudopower (omegaStep (k i)) = Order.succ (omegaStep (k i)))
    (hC : PcfProject.Stationary C) (hD : IsClub D)
    (hshort : ∀ i ∈ D, i ∈ StrictLimitPoints C → ∀ U, CutLaw C i U →
      ∀ a : ℕ, ∃ n ≥ a, ∃ ν,
        HasTrueCofinality (frame (pairedRow k (fun _ => n)) U) (length ν) ∧
          ν < finStep (omegaStep (k i)) (n+1)) : OmegaOneClub k μ := by
  by_contra hn
  obtain ⟨a,hs⟩ := hf.stationary_full_rows hm hd hu hk hb hg hc he hw hn hC
  obtain ⟨i,⟨hi,W,hw',_,hv⟩,hi'⟩ := stationary_meets_club hs hD
  obtain ⟨n,hn',ν,hν,hlt⟩ := hshort i hi' hi W hw' a
  obtain ⟨ρ,_,hρ,hle⟩ := hv.2.2 n hn'
  exact hlt.not_ge (hle.trans_eq (unique_tcf _ hρ hν))

end InfinitaryCombinatorics.PCF

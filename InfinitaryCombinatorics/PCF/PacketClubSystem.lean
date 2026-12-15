import InfinitaryCombinatorics.PCF.CoherentJumps

/-!
# Persistence under every subsequent club restriction

The descending sequence of stationary tests and their windows
are fixed before selecting the club A. The witnessing club of cuts
can then depend on A.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i j ε : Point δ} {C E T : Set (Point δ)} {U : Ideal (Point δ)}
  {B : Cardinal.{u} → Set (Point δ × ℕ)} {d m n w : ℕ}
  {S : ℕ → Set (Point δ)} {p q : ℕ → ℕ} {A R : Set (Point δ)}

def PacketClubSystem (k : Point δ → Cardinal.{u}) (μ : Cardinal.{u})
    (E T : Set (Point δ)) (S : ℕ → Set (Point δ)) (p q : ℕ → ℕ)
    (ε : Point δ) : Prop :=
  ∀ A : Set (Point δ), IsClub A → ∃ D ⊆ A, IsClub D ∧
    (∀ i ∈ D, ∃ τ, CoherentAt k μ E T S p q ε A i τ) ∧
    PcfProject.Stationary {i ∈ D | ∃ τ, omegaStep (omegaStep (k i)) < τ ∧
      CoherentAt k μ E T S p q ε A i τ}

theorem StationaryPackets.club_system (h : StationaryPackets k B E S p q ε)
    (hf : FiniteRowClub k μ)
    (hm : μ.IsSingular) (hd : δ.IsRegular) (hu : ℵ₀ < δ)
    (hk : ∀ i, δ < k i) (hb : ∀ i, k i < μ)
    (hg : StrictMono k) (hc : ContinuousBelow k)
    (he : ∀ ξ < μ, ∃ i, ξ < k i)
    (hw : ∀ i, pseudopower (omegaStep (k i)) = Order.succ (omegaStep (k i)))
    (hB : JechSystem (rowArray k) B) (hP : TracePlateau k μ B T d) (hs : S 0 ⊆ T)
    (hbad : ¬ OmegaOneClub k μ) :
    PacketClubSystem k μ E T S p q ε := by
  letI := Cardinal.noMaxOrder hd.aleph0_le
  letI := point_nonempty hd
  have hco : Order.cof (Point δ) = δ := (Ordinal.cof_toType _).trans hd.cof_ord
  have hcf := hco.trans_ne hu.ne'
  have hω : Cardinal.lift.{u,0} (#ℕ) < Cardinal.lift.{0,u} (Order.cof (Point δ)) := by
    simpa only [mk_nat,lift_aleph0,hco] using
      (Cardinal.lift_lt.mpr hu : Cardinal.lift.{0,u} ℵ₀ < Cardinal.lift.{0,u} δ)
  intro A hA
  obtain ⟨u,hu'⟩ := exists_gt ε
  have ha (n) := strictLimitPoints_isClub hcf
    (stationary_isCofinal (stationary_inter_isClub hcf (h.stationary n) hA))
  let D := A ∩ (Ici u ∩ ⋂ n, StrictLimitPoints (S n ∩ A))
  have hD : IsClub D := hA.inter hcf
    ((isClub_Ici u).inter hcf (IsClub.iInter hcf hω ha))
  have hv (i) (hi : i ∈ D) : ∃ τ, CoherentAt k μ E T S p q ε A i τ := by
    have hx := mem_iInter.mp hi.2.2
    have hχ := hc.singular hg (isSuccLimit_of_mem_strictLimitPoints_univ
      (strictLimitPoints_mono (subset_univ _) (hx 0))) hu (hk i)
    obtain ⟨t,hit⟩ := exists_gt i
    obtain ⟨j,hj,htj⟩ := stationary_isCofinal hP.stationary t
    have hμ := (omegaStep_le (hg (hit.trans_le htj)) (hP.singular j hj)).trans_lt (hb j)
    exact h.coherent hm (fun t => (hu.trans (hk t)).le)
      (fun t => (mk_ord_toType δ).trans_lt (hk t)) hg hc hw hB hP hs
      (hu'.trans_le hi.2.1) hχ hμ hx
  refine ⟨D,inter_subset_left,hD,hv,?_⟩
  have hstat : PcfProject.Stationary (E ∩ Ioi ε) :=
    stationary_mono (fun _ hj => ⟨h.sub 0 hj.1,hu'.trans_le hj.2⟩)
      (stationary_inter_isClub hcf (h.stationary 0) (isClub_Ici u))
  refine stationary_mono ?_ (stationary_inter_isClub hcf
    (hf.stationary_terminal_jumps hm hd hu hk hb hg hc he hw hstat hbad) hD)
  rintro i ⟨⟨_,V,hl,ν,hν,hval⟩,hi⟩
  obtain ⟨τ,hτ⟩ := hv i hi
  have hc' := hτ
  obtain ⟨_,_,_,htop,_,_⟩ := hc'
  exact ⟨hi,τ,hν.trans_le (htop.2 _ (hl.on_prefix hval)),hτ⟩

end InfinitaryCombinatorics.PCF

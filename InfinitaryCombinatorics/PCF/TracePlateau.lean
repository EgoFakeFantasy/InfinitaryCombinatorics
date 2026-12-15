import InfinitaryCombinatorics.PCF.DoubleEdgeClub

/-!
# A uniform vertical threshold inside an arbitrary stationary trace

The finite-row spectra have their original global address sets. The
chosen threshold, the stationary sites, and the system of generators
will remain fixed when the individual tail ultrafilters vary.
Compare Gitik–Schindler–Shelah, Sh:805, Theorem 2.7.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i : Point δ} {C E T : Set (Point δ)} {U : Ideal (Point δ)}
  {B : Cardinal.{u} → Set (Point δ × ℕ)} {d : ℕ}

/-- A stationary trace on which the late finite addresses fall
into their own terminal generator, uniformly in the site. -/
structure TracePlateau (k : Point δ → Cardinal.{u}) (μ : Cardinal.{u})
    (B : Cardinal.{u} → Set (Point δ × ℕ)) (E : Set (Point δ)) (d : ℕ) : Prop where
  stationary : PcfProject.Stationary E
  singular : ∀ i ∈ E, (k i).IsSingular
  rows : ∀ n : ℕ, ∀ τ < μ, OnSupport (fun j => finStep (k j) (n+1)) E τ →
    τ ∈ range (fun j => finStep (k j) (n+1))
  tail : ∀ j ∈ E, ∀ n ≥ d, (j,n+1) ∈ B (Order.succ (omegaStep (k j)))

theorem FiniteRowClub.trace_plateau (hf : FiniteRowClub k μ)
    (hd : δ.IsRegular) (hu : ℵ₀ < δ) (hk : ∀ i, δ < k i)
    (hg : StrictMono k) (hc : ContinuousBelow k)
    (hw : ∀ i, pseudopower (omegaStep (k i)) = Order.succ (omegaStep (k i)))
    (hB : JechSystem (rowArray k) B) (hC : PcfProject.Stationary C) :
    ∃ E ⊆ C, ∃ d, TracePlateau k μ B E d := by
  letI := Cardinal.noMaxOrder hd.aleph0_le
  letI := point_nonempty hd
  have hco : Order.cof (Point δ) = δ := (Ordinal.cof_toType _).trans hd.cof_ord
  have hcf := hco.trans_ne hu.ne'
  have hω : Cardinal.lift.{u,0} (#ℕ) < Cardinal.lift.{0,u} (Order.cof (Point δ)) := by
    simpa only [mk_nat,lift_aleph0,hco] using
      (Cardinal.lift_lt.mpr hu : Cardinal.lift.{0,u} ℵ₀ < Cardinal.lift.{0,u} δ)
  choose P hP hrow using hf
  have hlim := strictLimitPoints_isClub hcf (E := (univ : Set (Point δ)))
    (fun i => ⟨i,trivial,le_rfl⟩)
  have hall := stationary_inter_isClub hcf hC (hlim.inter hcf (IsClub.iInter hcf hω hP))
  have hb (i) := (hu.trans (hk i)).le
  have hp (i) := (mk_ord_toType δ).trans_lt (hk i)
  have hr := rowArray_regular hb
  have hprog := rowArray_progressive hb hp
  choose m hm using fun i => omegaStep_tail (hb i) hr hprog (hw i)
    (r := fun n => (i,n+1)) (fun _ => rfl) (hB.generates _)
  obtain ⟨r,E,hE,hs,hconst⟩ := exists_stationary_eqOn_const_of_small_codomain
    hcf hω m hall
  have hsing (i) (hi : i ∈ E) : (k i).IsSingular :=
    hc.singular hg (isSuccLimit_of_mem_strictLimitPoints_univ (hE hi).2.1) hu (hk i)
  refine ⟨E,fun _ hj => (hE hj).1,r,hs,hsing,?_,?_⟩
  · exact fun n τ ht hon => hrow n τ ht (hon.mono (fun _ hj => mem_iInter.mp (hE hj).2.2 n))
  exact fun j hj n hn => hm j n ((show m j = r from hconst hj).trans_le hn)

theorem TracePlateau.restrict (h : TracePlateau k μ B E d)
    (hC : PcfProject.Stationary C) (he : C ⊆ E) : TracePlateau k μ B C d :=
  ⟨hC,fun j hj => h.singular j (he hj),fun n τ ht hon => h.rows n τ ht (hon.mono he),
    fun j hj => h.tail j (he hj)⟩

end InfinitaryCombinatorics.PCF

import InfinitaryCombinatorics.PCF.Sh805.Receivers

/-!
# A single omitted earlier terminal as the late-row witness

The anchor does not depend on the height of the positive finite row.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

section LawCluster

variable {I : Type u} {J : Type*} {𝒜 : Set (Ideal I)} {𝒰 : Ideal I}
  {Q : J → I → Prop} {G : J → Set (Ideal I)}

/-- An ultrafilter retaining all the tests common to the given laws. -/
structure LawCluster (𝒜 : Set (Ideal I)) (𝒰 : Ideal I) : Prop where
  ultra : 𝒰.IsUltrafilterDual
  small : ∀ A : I → Prop, (∀ W ∈ 𝒜, W.Small A) → 𝒰.Small A

theorem LawCluster.retain (h : LawCluster 𝒜 𝒰) {E : I → Prop}
    (he : ∀ W ∈ 𝒜, W.Eventually E) : 𝒰.Eventually E :=
  h.small _ he

end LawCluster

section DefectLawClosure

variable {δ μ τ ν γ : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i j : Point δ} {C E T R D : Set (Point δ)} {U : Ideal (Point δ)}
  {B : Cardinal.{u} → Set (Point δ × ℕ)} {n d N : ℕ}
  {P : ℕ → Set (Point δ)} {r f : ℕ → ℕ} {V : Point δ → Ideal (Point δ)}
  {b : Point δ → Cardinal.{u}} {s : Point δ → ULift.{u} ℕ → Cardinal.{u}}
  {F : Set Cardinal.{u}} {Z Y : Set ℕ} {L : Ideal (ULift.{u} ℕ)}
  {K : Ideal (Point δ × ℕ)}
  {A X : Set (Point δ)} {W : Ideal (Point δ)} {a : ULift.{u} ℕ → Cardinal.{u}}
  {x : ℕ → Point δ} {z : ℕ → Set ℕ} {q : ℕ → Cardinal.{u}}
  {Y₀ : ℕ → Set (Point δ)} {a₀ : ℕ → Cardinal.{u}} {d₀ : ℕ}
  {H : ℕ → Point δ → Ideal (Point δ)} {c : ℕ → Point δ → Cardinal.{u}}

theorem LawCluster.cut {𝒜 : Set (Ideal (Point δ))} (h : LawCluster 𝒜 U)
    (hc : ∀ W ∈ 𝒜, CutLaw C i W) : CutLaw C i U :=
  ⟨h.ultra,h.retain (fun W hw => (hc W hw).sites),
    fun j hj => h.retain (fun W hw => (hc W hw).finalSeg j hj)⟩

end DefectLawClosure

section SharedCutAnchor

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {C D E S H T X : Set (Point δ)} {U : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {d a m n : ℕ}
  {i p j : Point δ}

/-- The same p works at all i. In particular the law at i can be
tested against destinations other than i. -/
structure SharedCutAnchor (k : Point δ → Cardinal.{u}) (μ : Cardinal.{u})
    (G : Cardinal.{u} → Set (Point δ × ℕ)) (E : Set (Point δ))
    (p i : Point δ) (a : ℕ) : Prop where
  limit : i ∈ StrictLimitPoints E
  countable : Order.cof (Iio i) = ℵ₀
  below : omegaStep (k i) < μ
  early : p < i
  omitted : (p,0) ∉ G (horizontalRow k 0 i)
  avoid : ∀ n ≥ a, (p,n+1) ∉ G (horizontalRow k 0 i)
  own : ∀ n ≥ a, (i,n+1) ∈ G (horizontalRow k 0 i)
  anchor : ∃ K, CutLaw E i K ∧ RowAnchor μ G p K

theorem TracePlateau.common_floor (q : TracePlateau k μ G E d)
    (h : CutRowData k μ G C) (hd : δ.IsRegular) (hi : Order.cof (Iio i) = ℵ₀)
    (ho : (p,0) ∉ G (horizontalRow k 0 i))
    (ha : ∃ K, CutLaw E i K ∧ RowAnchor μ G p K) (hp : p < i) :
    ∃ a ≥ d, SharedCutAnchor k μ G E p i a := by
  letI := Cardinal.noMaxOrder hd.aleph0_le
  obtain ⟨t,hit⟩ := exists_gt i
  obtain ⟨l,hl,htl⟩ := stationary_isCofinal q.stationary t
  have hb := (omegaStep_le (h.strict (hit.trans_le htl)) (q.singular l hl)).trans_lt (h.below l)
  obtain ⟨r,hr⟩ := missing_pure_tail h.aleph h.vertical h.system ho
  obtain ⟨s,hs⟩ := omegaStep_tail (h.aleph i) (rowArray_regular h.aleph)
    (rowArray_progressive h.aleph h.size) (h.vertical i) (r := fun n => (i,n+1))
    (fun _ => rfl) (h.system.generates _)
  refine ⟨max d (max r s),le_max_left _ _,ha.choose_spec.1.strict_limit,
    hi,hb,hp,ho,?_,?_,ha⟩
  · exact fun n hn => hr n ((le_max_left _ _).trans ((le_max_right _ _).trans hn))
  exact fun n hn => hs n ((le_max_right _ _).trans ((le_max_right _ _).trans hn))

end SharedCutAnchor

section OmittedCutAnchor

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {C D E S H T X : Set (Point δ)} {U : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {d a m n : ℕ}
  {i p j : Point δ}

theorem TracePlateau.shared_anchor (q : TracePlateau k μ G E d)
    (h : CutRowData k μ G C) (hc : IsClub C) (hd : δ.IsRegular)
    (hf : FiniteRowClub k μ) (he : ∀ ξ < μ, ∃ i, ξ < k i)
    (hbad : ¬ OmegaOneClub k μ) :
    ∃ p ∈ E, ∃ a ≥ d, PcfProject.Stationary
      {i | SharedCutAnchor k μ G E p i a} := by
  classical
  letI := Cardinal.noMaxOrder hd.aleph0_le
  letI := point_nonempty hd
  have hco : Order.cof (Point δ) = δ := (Ordinal.cof_toType _).trans hd.cof_ord
  have hcf := hco.trans_ne h.uncountable.ne'
  have hω : Cardinal.lift.{u,0} (#ℕ) < Cardinal.lift.{0,u} (Order.cof (Point δ)) := by
    simpa only [mk_nat,lift_aleph0,hco] using
      (Cardinal.lift_lt.mpr h.uncountable : Cardinal.lift.{0,u} ℵ₀ < Cardinal.lift.{0,u} δ)
  obtain ⟨F,hF,ha⟩ := row_anchor_club hd h.uncountable h.large h.system q.stationary q.rows
  have q' := q.restrict (stationary_inter_isClub hcf q.stationary hF) inter_subset_left
  obtain ⟨b,_,hs⟩ := q'.countable_full_rows h hc hd hf he hbad
  let Z := {i | Order.cof (Iio i) = ℵ₀ ∧
    ∃ K, CutLaw (E ∩ F) i K ∧ ∃ τ, FullRowsOn k K i b τ}
  have aux (i) (hi : i ∈ Z) : ∃ p < i, p ∈ E ∧ ∃ a ≥ d, SharedCutAnchor k μ G E p i a := by
    obtain ⟨hi',K,hK,τ,ht⟩ := hi
    have hf' := strictLimitPoints_subset_of_dirSupClosed hF.dirSupClosed
      (strictLimitPoints_mono inter_subset_right hK.strict_limit)
    have hl : horizontalRow k 0 i < τ :=
      (finStep_lt_omegaStep (omegaStep (k i)) 1).trans ht.2.1
    obtain ⟨p,hp,hpi,ho⟩ := missing_anchor_of_jump h.aleph h.size h.system hK ht.1 hl
    exact ⟨p,hpi,hp.1,q.common_floor h hd hi' ho (ha i hf' p hp hpi) hpi⟩
  choose! f hlt hmem haux using aux
  obtain ⟨p,Y,hY,hy,hyf⟩ := exists_stationary_subset_eqOn_const_of_small_initial_segments
    hcf (smallInitialSegments_ord_toType_of_isRegular hd) hs (f := f) hlt
  choose! g hge hg using haux
  obtain ⟨a,L,hL,hl,hla⟩ := exists_stationary_eqOn_const_of_small_codomain hcf hω g hy
  obtain ⟨i,hi⟩ := stationary_nonempty hl
  have hi' := hY (hL hi)
  refine ⟨p,(show f i = p from hyf (hL hi)) ▸ hmem i hi',a,
    (hge i hi').trans_eq (hla hi),PcfProject.stationary_mono ?_ hl⟩
  intro t ht
  change SharedCutAnchor k μ G E p t a
  rw [← show f t = p from hyf (hL ht),← show g t = a from hla ht]
  exact hg t (hY (hL ht))

end OmittedCutAnchor

section SharedCutFilter

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {C D E S H T X : Set (Point δ)} {U : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {d a m n : ℕ}
  {i p j : Point δ}

/-- j and i vary independently. No countable completeness of K
is used; each test is a separate eventual assertion. -/
theorem SharedCutAnchor.cross (z : SharedCutAnchor k μ G E p j a)
    (h : CutRowData k μ G C) :
    ∃ K, CutLaw E j K ∧ ∀ i, SharedCutAnchor k μ G E p i a →
      ∀ n ≥ a, K.Eventually fun l => (l,n+1) ∉ G (horizontalRow k 0 i) := by
  obtain ⟨K,hK,hp⟩ := z.anchor
  refine ⟨K,hK,fun i hi n hn => ?_⟩
  exact (hK.ultra.eventually_or_eventually_not
    (fun l => (l,n+1) ∈ G (horizontalRow k 0 i))).resolve_left
    (fun he => hi.avoid n hn (hp n _ (h.singular.isSuccLimit.succ_lt hi.below) he))

end SharedCutFilter

section SharedCutOmission

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {C D E S H T X : Set (Point δ)} {U : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {d a m n : ℕ}
  {i p j : Point δ}

/-- Retain the original range, including labels based at successor
addresses after i. Only m ≥ n is needed in the first block. -/
theorem SharedCutAnchor.high (z : SharedCutAnchor k μ G E p i a)
    (h : CutRowData k μ G C) (q : TracePlateau k μ G E d)
    (hx : X ⊆ E) (hu : CutLaw X i U) (hn : a ≤ n)
    (hm' : U.Eventually fun l => (l,n+1) ∉ G (horizontalRow k 0 i))
    (ht : HasTrueCofinality (frame (pairedRow k (fun _ => n)) U) (length ν)) :
    finStep (omegaStep (k i)) (n+1) ≤ ν := by
  by_contra! hlo
  have hl := isSuccLimit_of_mem_strictLimitPoints_univ
    (strictLimitPoints_mono (subset_univ _) z.limit)
  have hs := h.continuous.singular h.strict hl h.uncountable (h.large i)
  have hν := hlo.trans (finStep_lt z.below h.singular _)
  have hf := hu.lower h.continuous h.strict hl hs (fun j => finStep_regular (h.aleph j) n)
    (fun _ => lt_finStep_succ _ n) ht
  have hr := q.rows n ν hν ⟨U,hu.ultra,fun hw =>
    (hu.ultra.small_iff_not_eventually _).mp hw
      (U.eventually_mono hu.sites fun _ hp => hx hp.1),ht⟩
  obtain ⟨m,hm,hv⟩ := finite_level_of_row hs hf hlo hr
  have hh := pairedRow_generator h.aleph h.size h.system hu.ultra ht
  rw [hv] at hh
  exact hu.ultra.1.not_eventually_of_forall_not
    (fun l hx' => hx'.1 (h.system.transitive _ (i,m+1) (z.own _ (hn.trans hm)) hx'.2))
    (U.eventually_and hm' hh)

end SharedCutOmission

section SharedCutValues

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {C D E S H T X : Set (Point δ)} {U : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {d a m n : ℕ}
  {i p j : Point δ}

theorem SharedCutAnchor.values (z : SharedCutAnchor k μ G E p i a)
    (h : CutRowData k μ G C) (q : TracePlateau k μ G E d) (ha : d ≤ a)
    (hx : X ⊆ E) (hu : CutLaw X i U)
    (he : ∀ n ≥ a, U.Eventually fun l => (l,n+1) ∉ G (horizontalRow k 0 i)) :
    ∃ τ, FullRowsOn k U i a τ := by
  obtain ⟨τ,hτ,ht⟩ := ultra_tcf_indexed (a := horizontalRow k 0)
    (fun x => rowArray_regular h.aleph (x,0)) hu.ultra
  have hall (n : ℕ) (hn : a ≤ n) : ∃ ν ≤ τ,
      HasTrueCofinality (frame (pairedRow k (fun _ => n)) U) (length ν) ∧
        finStep (omegaStep (k i)) (n+1) ≤ ν := by
    obtain ⟨ν,_,hv⟩ := ultra_tcf_indexed (a := pairedRow k (fun _ => n))
      (fun t => finStep_regular (h.aleph t) n) hu.ultra
    exact ⟨ν,q.pure_le_terminal h.aleph h.size h.system (hu.enlarge hx) ht (ha.trans hn) hv,
      hv,z.high h q hx hu hn (he n hn) hv⟩
  refine ⟨τ,ht,?_,hall⟩
  refine lt_of_le_of_ne ?_ (fun heq =>
    (omegaStep_singular ((h.aleph i).trans (lt_omegaStep _).le)).not_isRegular (heq.symm ▸ hτ))
  by_contra! hlt
  obtain ⟨n,hn⟩ := below_omegaStep hlt
  obtain ⟨ν,hv,_,hν⟩ := hall (max a n) (le_max_left _ _)
  exact hn.not_ge ((((finStep_strictMono _).monotone
    (Nat.succ_le_succ (le_max_right a n))).trans hν).trans hv)

end SharedCutValues

end InfinitaryCombinatorics.PCF

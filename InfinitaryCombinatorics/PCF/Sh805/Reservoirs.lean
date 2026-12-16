import InfinitaryCombinatorics.PCF.Sh805.MissingAnchors

/-!
# Cut laws meeting stationary subtraces

Failure of the terminal club property supplies genuine cut laws at
countable-cofinality cuts over stationary subtraces. This is a
necessary consequence of failure, not its elimination.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

section ClubReading

variable {δ μ τ ν : Cardinal.{u}} {k b : Point δ → Cardinal.{u}}
  {C E H S T X Y D Z : Set (Point δ)} {J U V : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {a m n r d : ℕ}
  {i p j : Point δ} {P Q : Point δ → Set (Ideal (Point δ))}
  {𝒜 : Set (Ideal (Point δ))}

/-- One row to be scored; it does not have to be the terminal. -/
structure ClubReading (b : Point δ → Cardinal.{u}) : Prop where
  regular : ∀ j, (b j).IsRegular
  prog : ∀ j, #(Point δ) < b j

theorem ClubReading.realize (h : ClubReading b) (hu : U.IsUltrafilterDual) :
    ∃ τ : Cardinal.{u}, τ.IsRegular ∧ HasTrueCofinality (frame b U) (length τ) :=
  ultra_tcf_indexed h.regular hu

theorem ClubReading.closed_above (h : ClubReading b) (hc : LawCluster 𝒜 U)
    (hv : ∀ V ∈ 𝒜, V.IsUltrafilterDual)
    (he : ∀ V ∈ 𝒜, ∃ ρ, ν ≤ ρ ∧ HasTrueCofinality (frame b V) (length ρ))
    (ht : HasTrueCofinality (frame b U) (length τ)) : ν ≤ τ := by
  by_contra! hlt
  obtain ⟨B,hB⟩ := jech_9_5 h.regular h.prog
  have hm := (hB.readout_iff h.regular h.prog h.prog hc.ultra.1 id).mp ht
  have hx : U.Eventually fun j => j ∉ B τ := by
    apply hc.retain
    intro V hV
    obtain ⟨ρ,hr,ht'⟩ := he V hV
    exact ((hB.readout_iff h.regular h.prog h.prog (hv V hV).1 id).mp ht').2 _ (hlt.trans_le hr)
  exact hc.ultra.1.not_eventually_of_forall_not (fun _ h' => h'.2 h'.1) (U.eventually_and hm.1 hx)

end ClubReading

section ClubPressure

variable {δ μ τ ν : Cardinal.{u}} {k b : Point δ → Cardinal.{u}}
  {C E H S T X Y D Z : Set (Point δ)} {J U V : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {a m n r d : ℕ}
  {i p j : Point δ} {P Q : Point δ → Set (Ideal (Point δ))}
  {𝒜 : Set (Ideal (Point δ))}

def clubWindow (P : Point δ → Set (Ideal (Point δ))) (D : Set (Point δ)) (i : Point δ) :
    Set (Ideal (Point δ)) := {U ∈ P i | U.Eventually (· ∈ D)}

def clubSites (P : Point δ → Set (Ideal (Point δ))) (D : Set (Point δ)) : Set (Point δ) :=
  {i | (clubWindow P D i).Nonempty}

structure ClubPressure (E : Set (Point δ)) (P : Point δ → Set (Ideal (Point δ))) :
    Prop where
  cut : ∀ i U, U ∈ P i → CutLaw E i U
  closed : ∀ i U, LawCluster (P i) U → U ∈ P i
  many : ∀ D, IsClub D → PcfProject.Stationary (clubSites P D)

theorem clubWindow_mono (h : T ⊆ D) : clubWindow P T i ⊆ clubWindow P D i :=
  fun U hw => ⟨hw.1,U.eventually_mono hw.2 fun _ hh => h hh⟩

end ClubPressure

section ClubStabilize

variable {δ μ τ ν : Cardinal.{u}} {k b : Point δ → Cardinal.{u}}
  {C E H S T X Y D Z : Set (Point δ)} {J U V : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {a m n r d : ℕ}
  {i p j : Point δ} {P Q : Point δ → Set (Ideal (Point δ))}
  {𝒜 : Set (Ideal (Point δ))}
variable {f : Set (Point δ) → Point δ → Cardinal.{u}}

theorem cut_countable_club (hd : δ.IsRegular) (hu : ℵ₀ < δ)
    {A : ℕ → Set (Point δ)} (ha : ∀ n, IsClub (A n)) : IsClub (⋂ n, A n) := by
  letI := Cardinal.noMaxOrder hd.aleph0_le
  have hco : Order.cof (Point δ) = δ := (Ordinal.cof_toType _).trans hd.cof_ord
  have hω : Cardinal.lift.{u,0} (#ℕ) < Cardinal.lift.{0,u} (Order.cof (Point δ)) := by
    simpa only [mk_nat,lift_aleph0,hco] using
      (Cardinal.lift_lt.mpr hu : Cardinal.lift.{0,u} ℵ₀ < Cardinal.lift.{0,u} δ)
  exact IsClub.iInter (hco.trans_ne hu.ne') hω ha

end ClubStabilize

section ClubContact

variable {δ μ τ ν : Cardinal.{u}} {k b : Point δ → Cardinal.{u}}
  {C E H S T X Y D Z : Set (Point δ)} {J U V : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {a m n r d : ℕ}
  {i p j : Point δ} {P Q : Point δ → Set (Ideal (Point δ))}
  {𝒜 : Set (Ideal (Point δ))}

def HighContact (k : Point δ → Cardinal.{u}) (E : Set (Point δ)) (a : ℕ) (i : Point δ) :
    Set (Ideal (Point δ)) :=
  {U | CutLaw E i U ∧ Order.cof (Iio i) = ℵ₀ ∧ ∃ τ, FullRowsOn k U i a τ}

theorem CutRowData.reading (h : CutRowData k μ G C) (n : ℕ) :
    ClubReading (horizontalRow k n) := by
  refine ⟨fun j => rowArray_regular h.aleph (j,n),fun j => (h.size j).trans ?_⟩
  cases n with
  | zero => exact (lt_omegaStep _).trans (Order.lt_succ _)
  | succ n => exact lt_finStep_succ _ _

theorem LawCluster.has_law (h : LawCluster 𝒜 U) : 𝒜.Nonempty := by
  by_contra hn
  exact h.ultra.1 (h.small _ fun V hV => (hn ⟨V,hV⟩).elim)

end ClubContact

section ClubAnchorRefinement

variable {δ μ τ ν : Cardinal.{u}} {k b : Point δ → Cardinal.{u}}
  {C E H S T X Y D Z : Set (Point δ)} {J U V : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {a m n r d : ℕ}
  {i p j : Point δ} {P Q : Point δ → Set (Ideal (Point δ))}
  {𝒜 : Set (Ideal (Point δ))}

theorem TracePlateau.contact_cluster (q : TracePlateau k μ G E d)
    (h : CutRowData k μ G C) (ha : d ≤ a)
    (hc : LawCluster (HighContact k E a i) U) :
    U ∈ HighContact k E a i := by
  obtain ⟨V,hV⟩ := hc.has_law
  have hu := hc.cut (C := E) (i := i) fun _ hw => hw.1
  obtain ⟨τ,_,ht⟩ := (h.reading 0).realize hc.ultra
  have hv (W) (hw : W ∈ HighContact k E a i) := hw.1.ultra
  refine ⟨hu,hV.2.1,τ,ht,Order.succ_le_iff.mp
    ((h.reading 0).closed_above hc hv ?_ ht),?_⟩
  · rintro W ⟨_,_,ρ,hw,hh,_⟩
    exact ⟨ρ,Order.succ_le_of_lt hh,hw⟩
  intro n hn
  obtain ⟨ν,_,hm⟩ := (h.reading (n+1)).realize hc.ultra
  refine ⟨ν,q.pure_le_terminal h.aleph h.size h.system hu ht (ha.trans hn) hm,hm,
    (h.reading (n+1)).closed_above hc hv ?_ hm⟩
  rintro W ⟨_,_,σ,_,_,hw⟩
  obtain ⟨ρ,_,hp,hq⟩ := hw n hn
  exact ⟨ρ,hq,hp⟩

end ClubAnchorRefinement

section AnchorStock

variable {δ μ τ ν : Cardinal.{u}} {k b : Point δ → Cardinal.{u}}
  {C E H S T X Y D Z : Set (Point δ)} {J U V : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {a m n r d : ℕ}
  {i p j : Point δ} {P Q : Point δ → Set (Ideal (Point δ))}
  {𝒜 : Set (Ideal (Point δ))}

theorem SharedCutAnchor.enlarge (w : SharedCutAnchor k μ G T p i a)
    (he : T ⊆ E) : SharedCutAnchor k μ G E p i a := by
  obtain ⟨K,hK,hp⟩ := w.anchor
  exact ⟨strictLimitPoints_mono he w.limit,w.countable,w.below,w.early,w.omitted,
    w.avoid,w.own,K,hK.enlarge he,hp⟩

theorem SharedCutAnchor.retarget (w : SharedCutAnchor k μ G E p i a)
    (ha : ∃ K, CutLaw T i K ∧ RowAnchor μ G p K) :
    SharedCutAnchor k μ G T p i a :=
  ⟨ha.choose_spec.1.strict_limit,w.countable,w.below,w.early,w.omitted,w.avoid,w.own,ha⟩

def anchorStock (k : Point δ → Cardinal.{u}) (μ : Cardinal.{u})
    (G : Cardinal.{u} → Set (Point δ × ℕ)) (E : Set (Point δ)) (a : ℕ) :
    Set (Point δ) := {p ∈ E | PcfProject.Stationary
      {i | SharedCutAnchor k μ G E p i a}}

end AnchorStock

section AnchorStationaryStock

variable {δ μ τ ν : Cardinal.{u}} {k b : Point δ → Cardinal.{u}}
  {C E H S T X Y D Z : Set (Point δ)} {J U V : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {a m n r d : ℕ}
  {i p j : Point δ} {P Q : Point δ → Set (Ideal (Point δ))}
  {𝒜 : Set (Ideal (Point δ))}

theorem TracePlateau.stock (q : TracePlateau k μ G E d)
    (h : CutRowData k μ G C) (hc : IsClub C) (hd : δ.IsRegular)
    (hf : FiniteRowClub k μ) (he : ∀ ξ < μ, ∃ i, ξ < k i)
    (hbad : ¬ OmegaOneClub k μ) :
    ∃ a ≥ d, PcfProject.Stationary (anchorStock k μ G E a) := by
  classical
  letI := Cardinal.noMaxOrder hd.aleph0_le
  have hco := cof_ord_toType_ne_aleph0_of_isRegular_of_aleph0_lt hd h.uncountable
  by_contra hn
  have aux (n : ℕ) : ∃ D, IsClub D ∧ ∀ p ∈ D, p ∉ anchorStock k μ G E (max n d) := by
    apply (not_stationary_iff_exists_club_avoids _).mp
    exact fun hs => hn ⟨_,le_max_right n d,hs⟩
  choose D hD hw using aux
  have hS := stationary_inter_isClub hco q.stationary (cut_countable_club hd h.uncountable hD)
  obtain ⟨p,hp,a,ha,hs⟩ := (q.restrict hS inter_subset_left).shared_anchor h hc hd hf he hbad
  refine hw a p (mem_iInter.mp hp.2 a) ⟨hp.1,?_⟩
  rw [max_eq_left ha]
  exact stationary_mono (fun _ hi => SharedCutAnchor.enlarge hi inter_subset_left) hs

end AnchorStationaryStock

section AnchorStockTrace

variable {δ μ τ ν : Cardinal.{u}} {k b : Point δ → Cardinal.{u}}
  {C E H S T X Y D Z : Set (Point δ)} {J U V : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {a m n r d : ℕ}
  {i p j : Point δ} {P Q : Point δ → Set (Ideal (Point δ))}
  {𝒜 : Set (Ideal (Point δ))}

/-- Neither the threshold nor the ambient generator system depends on the
stationary subtrace. The chosen anchor can depend on it. -/
theorem TracePlateau.subtrace (q : TracePlateau k μ G E d)
    (h : CutRowData k μ G C) (hd : δ.IsRegular) (ha : d ≤ a)
    (ht : T ⊆ anchorStock k μ G E a) (hs : PcfProject.Stationary T) :
    PcfProject.Stationary (clubSites (HighContact k T a) univ) := by
  letI := Cardinal.noMaxOrder hd.aleph0_le
  have hco := cof_ord_toType_ne_aleph0_of_isRegular_of_aleph0_lt hd h.uncountable
  have qt := q.restrict hs (show T ⊆ E from fun _ h' => (ht h').1)
  obtain ⟨F,hF,hw⟩ := row_anchor_club hd h.uncountable h.large h.system hs qt.rows
  obtain ⟨p,hp⟩ := stationary_nonempty (stationary_inter_isClub hco hs hF)
  refine stationary_mono ?_ (stationary_inter_isClub hco (ht hp.1).2 hF)
  rintro i ⟨hi,hif⟩
  have z := hi.retarget (hw i hif p hp hi.early)
  obtain ⟨K,hK,hn⟩ := z.cross h
  exact ⟨K,⟨hK,z.countable,z.values h qt ha Subset.rfl hK (hn i z)⟩,
    K.eventually_of_forall fun _ => trivial⟩

end AnchorStockTrace

section ClubReservoir

variable {δ μ τ ν : Cardinal.{u}} {k b : Point δ → Cardinal.{u}}
  {C E H S T X Y D Z : Set (Point δ)} {J U V : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {a m n r d : ℕ}
  {i p j : Point δ} {P Q : Point δ → Set (Ideal (Point δ))}
  {𝒜 : Set (Ideal (Point δ))}

structure ClubReservoir (E : Set (Point δ)) (P : Point δ → Set (Ideal (Point δ)))
    : Prop extends ClubPressure E P where
  full : ∀ T ⊆ E, PcfProject.Stationary T → PcfProject.Stationary (clubSites P T)

theorem TracePlateau.reservoir (q : TracePlateau k μ G E d)
    (h : CutRowData k μ G C) (hd : δ.IsRegular) (ha : d ≤ a)
    (hs : PcfProject.Stationary (anchorStock k μ G E a)) :
    ClubReservoir (anchorStock k μ G E a) (HighContact k (anchorStock k μ G E a) a) := by
  letI := Cardinal.noMaxOrder hd.aleph0_le
  have hco := cof_ord_toType_ne_aleph0_of_isRegular_of_aleph0_lt hd h.uncountable
  let A := anchorStock k μ G E a
  have qA := q.restrict hs (show A ⊆ E from fun _ h' => h'.1)
  have all (Y) (ht : Y ⊆ A) (hy : PcfProject.Stationary Y) :
      PcfProject.Stationary (clubSites (HighContact k A a) Y) := by
    refine stationary_mono ?_ (q.subtrace h hd ha ht hy)
    rintro i ⟨K,⟨hK,hf,htc⟩,_⟩
    exact ⟨K,⟨hK.enlarge ht,hf,htc⟩,K.eventually_mono hK.sites fun _ h' => h'.1⟩
  refine ⟨⟨fun _ _ h' => h'.1,fun _ _ hc => qA.contact_cluster h ha hc,?_⟩,all⟩
  intro D hD
  refine stationary_mono ?_ (all _ inter_subset_left (stationary_inter_isClub hco hs hD))
  rintro i ⟨U,hh⟩
  exact ⟨U,clubWindow_mono inter_subset_right hh⟩

end ClubReservoir

section ClubReservoirSupply

variable {δ μ τ ν : Cardinal.{u}} {k b : Point δ → Cardinal.{u}}
  {C E H S T X Y D Z : Set (Point δ)} {J U V : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {a m n r d : ℕ}
  {i p j : Point δ} {P Q : Point δ → Set (Ideal (Point δ))}
  {𝒜 : Set (Ideal (Point δ))}

theorem FiniteRowClub.reservoir (hf : FiniteRowClub k μ)
    (hm : μ.IsSingular) (hd : δ.IsRegular) (hu : ℵ₀ < δ)
    (hk : ∀ i, δ < k i) (hb : ∀ i, k i < μ)
    (hg : StrictMono k) (hc : ContinuousBelow k)
    (he : ∀ ξ < μ, ∃ i, ξ < k i)
    (hw : ∀ i, pseudopower (omegaStep (k i)) = Order.succ (omegaStep (k i)))
    (hbad : ¬ OmegaOneClub k μ) (hS : PcfProject.Stationary S) :
    ∃ C E G d a, E ⊆ S ∧ CutRowData k μ G C ∧ TracePlateau k μ G E d ∧
      d ≤ a ∧ ClubReservoir E (HighContact k E a) := by
  obtain ⟨C,_,_,G,_,_,_,L⟩ := hf.receiver_data hm hd hu hk hb hg hc hw IsClub.univ
  have h := L.cutRowData hm hu hk hb hg hc hw
  obtain ⟨E,hE,d,q⟩ := hf.trace_plateau hd hu hk hg hc hw h.system hS
  obtain ⟨a,ha,hs⟩ := q.stock h L.ambient hd hf he hbad
  exact ⟨C,anchorStock k μ G E a,G,d,a,fun _ h' => hE h'.1,h,q.restrict hs (fun _ h' => h'.1),ha,
    q.reservoir h hd ha hs⟩

end ClubReservoirSupply

end InfinitaryCombinatorics.PCF

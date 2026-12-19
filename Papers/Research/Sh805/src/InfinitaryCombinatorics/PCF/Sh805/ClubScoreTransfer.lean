import InfinitaryCombinatorics.PCF.Sh805.OwnerBands
import InfinitaryCombinatorics.PCF.Sh805.SharedHighTransfer
import InfinitaryCombinatorics.PCF.Sh805.StationaryPanelWitness

/-!
# The owner exclusion includes actual split endpoints and all original inner lengths
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ χ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {C E H S T X Y : Set (Point δ)} {J U : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {a m n R : ℕ}
  {i j : Point δ} {e f : ℕ → Point δ} {x : Point δ → ℕ → Point δ}
  {q : Point δ → Point δ} {b c : ℕ → Cardinal.{u}}
  {L : ℕ → Point δ → Cardinal.{u}}
  {P : ℕ × ℕ → Point δ → Prop} {z : ℕ × ℕ → Prop}
  {Z : Set (Point δ)} {N : ℕ}
  {r : ℕ → ℕ} {h t : Point δ → ℕ} {g : ℕ → Point δ → Ordinal.{u}}
  {p y y' : Point δ → Cardinal.{u}} {D : Point δ → Ideal (Point δ)}
  {d : ℕ → ProfileRequest k e x L c a R}
  {η : ℕ → Point δ → Cardinal.{u}} {u : Point δ → ℕ}

theorem OwnerTest.not_original (w : OwnerTest d g η Z q m n j) :
    η m j ≠ L n j ∧ ∀ l ∈ ownerPacket Z q j, η m j ≠ horizontalRow k n l := by
  have hx := Set.disjoint_left.mp w.avoid w.endpoint_mem
  rw [w.raw] at hx
  exact ⟨fun he => hx (Or.inl he),fun l hl he => hx (Or.inr ⟨l,hl,he.symm⟩)⟩

end InfinitaryCombinatorics.PCF

/-!
# Compactness tests for true cofinality on arbitrary closed families of laws
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k b : Point δ → Cardinal.{u}}
  {C E H S T X Y D Z : Set (Point δ)} {J U V : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {a m n r d : ℕ}
  {i p j : Point δ} {P Q : Point δ → Set (Ideal (Point δ))}
  {𝒜 : Set (Ideal (Point δ))}

theorem ClubReading.closed (h : ClubReading b) (hc : LawCluster 𝒜 U)
    (hv : ∀ V ∈ 𝒜, V.IsUltrafilterDual)
    (ht : ∀ V ∈ 𝒜, HasTrueCofinality (frame b V) (length τ)) :
    HasTrueCofinality (frame b U) (length τ) := by
  obtain ⟨B,hB⟩ := jech_9_5 h.regular h.prog
  apply (hB.readout_iff h.regular h.prog h.prog hc.ultra.1 id).mpr
  have hw (V) (hm : V ∈ 𝒜) :=
    (hB.readout_iff h.regular h.prog h.prog (hv V hm).1 id).mp (ht V hm)
  exact ⟨hc.retain fun V hm => (hw V hm).1,
    fun _ h' => hc.retain fun V hm => (hw V hm).2 _ h'⟩

end InfinitaryCombinatorics.PCF

/-!
# The maximum over a closed family is an actual ultrafilter reading
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k b : Point δ → Cardinal.{u}}
  {C E H S T X Y D Z : Set (Point δ)} {J U V : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {a m n r d : ℕ}
  {i p j : Point δ} {P Q : Point δ → Set (Ideal (Point δ))}
  {𝒜 : Set (Ideal (Point δ))}

def ClubScores (b : Point δ → Cardinal.{u}) (𝒜 : Set (Ideal (Point δ))) :
    Set Cardinal.{u} := {τ | ∃ U ∈ 𝒜, HasTrueCofinality (frame b U) (length τ)}

theorem ClubReading.greatest (h : ClubReading b) (hne : 𝒜.Nonempty)
    (hv : ∀ V ∈ 𝒜, V.IsUltrafilterDual)
    (hc : ∀ V, LawCluster 𝒜 V → V ∈ 𝒜) :
    ∃ τ, IsGreatest (ClubScores b 𝒜) τ := by
  obtain ⟨D,hD⟩ := hne
  obtain ⟨σ,_,hs⟩ := h.realize (hv D hD)
  let Y := ClubScores b 𝒜
  let G (q : Y) := {U ∈ 𝒜 | ∃ ν, q.val ≤ ν ∧ HasTrueCofinality (frame b U) (length ν)}
  have hg (q : Y) : ∃ U ∈ G q, U.IsUltrafilterDual := by
    obtain ⟨U,hU,ht⟩ := q.property
    exact ⟨U,⟨hU,_,le_rfl,ht⟩,hv _ hU⟩
  have hall {p q : Y} (hp : p ≤ q) : G q ⊆ G p := by
    rintro U ⟨hU,ν,hq,ht⟩
    exact ⟨hU,ν,le_trans hp hq,ht⟩
  have hd (p q : Y) : ∃ t, G t ⊆ G p ∧ G t ⊆ G q :=
    ⟨max p q,hall (le_max_left _ _),hall (le_max_right _ _)⟩
  have hσ : σ ∈ Y := ⟨D,hD,hs⟩
  obtain ⟨U,hU⟩ := law_cluster_of_directed ⟨⟨σ,hσ⟩⟩ hg hd
  have hu := hc U ((hU ⟨σ,hσ⟩).enlarge (fun _ hw => hw.1))
  obtain ⟨τ,_,ht⟩ := h.realize (hv U hu)
  exact ⟨τ,⟨U,hu,ht⟩,fun ν hn => h.closed_above (hU ⟨ν,hn⟩)
    (fun _ hw => hv _ hw.1) (fun _ hw => hw.2) ht⟩

end InfinitaryCombinatorics.PCF

/-!
# A closed family of genuine cut laws surviving every global club
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k b : Point δ → Cardinal.{u}}
  {C E H S T X Y D Z : Set (Point δ)} {J U V : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {a m n r d : ℕ}
  {i p j : Point δ} {P Q : Point δ → Set (Ideal (Point δ))}
  {𝒜 : Set (Ideal (Point δ))}

theorem ClubPressure.window (v : ClubPressure E P) (hc : LawCluster (clubWindow P D i) U) :
    U ∈ clubWindow P D i :=
  ⟨v.closed _ _ (hc.enlarge fun _ h => h.1),hc.retain fun _ h => h.2⟩

theorem ClubPressure.top (v : ClubPressure E P) (h : ClubReading b) (hi : i ∈ clubSites P D) :
    ∃ τ, IsGreatest (ClubScores b (clubWindow P D i)) τ :=
  h.greatest hi (fun _ h' => (v.cut _ _ h'.1).ultra) (fun _ hc => v.window hc)

end InfinitaryCombinatorics.PCF

/-!
# Scores are regular, progressive, and monotone on nonempty restrictions
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k b : Point δ → Cardinal.{u}}
  {C E H S T X Y D Z : Set (Point δ)} {J U V : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {a m n r d : ℕ}
  {i p j : Point δ} {P Q : Point δ → Set (Ideal (Point δ))}
  {𝒜 : Set (Ideal (Point δ))}

structure ClubPeakMap (P : Point δ → Set (Ideal (Point δ))) (b : Point δ → Cardinal.{u})
    (f : Set (Point δ) → Point δ → Cardinal.{u}) : Prop where
  valid : ∀ D, ClubReading (f D)
  greatest : ∀ D i, i ∈ clubSites P D → IsGreatest (ClubScores b (clubWindow P D i)) (f D i)

variable {f : Set (Point δ) → Point δ → Cardinal.{u}}

theorem ClubPeakMap.mono (w : ClubPeakMap P b f) (h : T ⊆ D) (ht : i ∈ clubSites P T) :
    f T i ≤ f D i := by
  obtain ⟨U,hU,hτ⟩ := (w.greatest T i ht).1
  have hm := clubWindow_mono h hU
  exact (w.greatest D i ⟨U,hm⟩).2 ⟨U,hm,hτ⟩

theorem ClubReading.high (h : ClubReading b) (hu : U.IsUltrafilterDual)
    (ht : HasTrueCofinality (frame b U) (length τ)) : #(Point δ) < τ := by
  obtain ⟨B,hB⟩ := jech_9_5 h.regular h.prog
  have hh := (hB.readout_iff h.regular h.prog h.prog hu.1 id).mp ht
  by_contra hn
  exact hu.1.not_eventually_of_forall_not
    (fun j hj => hn ((h.prog j).trans_le ((hB.generates _).le h.regular hj))) hh.1

theorem ClubPressure.peaks (v : ClubPressure E P) (h : ClubReading b) :
    ∃ f, ClubPeakMap P b f := by
  classical
  have aux (D : Set (Point δ)) (i : Point δ) : ∃ τ : Cardinal.{u},
      τ.IsRegular ∧ #(Point δ) < τ ∧
      (i ∈ clubSites P D → IsGreatest (ClubScores b (clubWindow P D i)) τ) := by
    by_cases hi : i ∈ clubSites P D
    · obtain ⟨τ,hm⟩ := v.top h hi
      obtain ⟨U,hU,ht⟩ := hm.1
      have hu := (v.cut _ _ hU.1).ultra
      exact ⟨τ,true_length_regular h.regular hu.1 ht,h.high hu ht,fun _ => hm⟩
    exact ⟨b i,h.regular i,h.prog i,fun h' => (hi h').elim⟩
  choose f hr hp hf using aux
  exact ⟨f,fun D => ⟨hr D,hp D⟩,hf⟩

end InfinitaryCombinatorics.PCF

/-!
# A peak score stable on stationary sets under every subsequent club thinning
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k b : Point δ → Cardinal.{u}}
  {C E H S T X Y D Z : Set (Point δ)} {J U V : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {a m n r d : ℕ}
  {i p j : Point δ} {P Q : Point δ → Set (Ideal (Point δ))}
  {𝒜 : Set (Ideal (Point δ))}

variable {f : Set (Point δ) → Point δ → Cardinal.{u}}

theorem ClubPeakMap.stable (w : ClubPeakMap P b f) (v : ClubPressure E P)
    (hd : δ.IsRegular) (hu : ℵ₀ < δ) :
    ∃ D, IsClub D ∧ ∀ T, IsClub T → PcfProject.Stationary
      {i ∈ clubSites P (D ∩ T) | f (D ∩ T) i = f D i} := by
  classical
  letI := Cardinal.noMaxOrder hd.aleph0_le
  have hco := cof_ord_toType_ne_aleph0_of_isRegular_of_aleph0_lt hd hu
  by_contra hn
  let A := {D : Set (Point δ) // IsClub D}
  have lower (D : A) : ∃ T : A, T.val ⊆ D.val ∧
      ∀ i ∈ T.val, i ∈ clubSites P T.val → f T.val i < f D.val i := by
    have bad := fun h' => hn ⟨D.val,D.property,h'⟩
    obtain ⟨T,hT⟩ := not_forall.mp bad
    obtain ⟨ht,hns⟩ := Classical.not_imp.mp hT
    obtain ⟨X,hX,hno⟩ := (not_stationary_iff_exists_club_avoids _).mp hns
    refine ⟨⟨D.val ∩ T ∩ X,(D.property.inter hco ht).inter hco hX⟩,
      fun _ hx => hx.1.1,fun i hi hm => ?_⟩
    have hh : i ∈ clubSites P (D.val ∩ T) := by
      obtain ⟨U,hU⟩ := hm
      exact ⟨U,clubWindow_mono inter_subset_left hU⟩
    exact (w.mono inter_subset_left hm).trans_lt ((w.mono inter_subset_left hh).lt_of_ne
      (fun he => hno i hi.2 ⟨hh,he⟩))
  choose g _hs hg using lower
  let A₀ : A := ⟨univ,IsClub.univ⟩
  let a (n : ℕ) := (g^[n]) A₀
  let D (n : ℕ) := (a n).val
  have hd' := cut_countable_club hd hu (A := D) fun n => (a n).property
  obtain ⟨i,⟨U,hU⟩,hi⟩ := v.many _ hd' _ hd'
  have aux (n : ℕ) : f (D (n+1)) i < f (D n) i := by
    have he : D (n+1) = (g (a n)).val := by simp only [D,a,Function.iterate_succ_apply']
    have hm : i ∈ clubSites P (D (n+1)) :=
      ⟨U,clubWindow_mono (iInter_subset D (n+1)) hU⟩
    have h' := mem_iInter.mp hi (n+1)
    rw [he] at hm h' ⊢
    exact hg (a n) i h' hm
  obtain ⟨_,⟨n,rfl⟩,hmin⟩ := wellFounded_lt.has_min
    (range fun n => f (D n) i) ⟨_,0,rfl⟩
  exact hmin _ ⟨n+1,rfl⟩ (aux n)

end InfinitaryCombinatorics.PCF

/-!
# Scoring one more actual product retains the full club-survival property
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k b : Point δ → Cardinal.{u}}
  {C E H S T X Y D Z : Set (Point δ)} {J U V : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {a m n r d : ℕ}
  {i p j : Point δ} {P Q : Point δ → Set (Ideal (Point δ))}
  {𝒜 : Set (Ideal (Point δ))}

theorem ClubPressure.score (v : ClubPressure E P) (h : ClubReading b)
    (hd : δ.IsRegular) (hu : ℵ₀ < δ) :
    ∃ (s : Point δ → Cardinal.{u}) (Q : Point δ → Set (Ideal (Point δ))),
      ClubReading s ∧ ClubPressure E Q ∧ (∀ i, Q i ⊆ P i) ∧
      ∀ i U, U ∈ Q i → HasTrueCofinality (frame b U) (length (s i)) := by
  obtain ⟨f,hf⟩ := v.peaks h
  obtain ⟨D,_,hs⟩ := hf.stable v hd hu
  let Q (i : Point δ) := {U ∈ clubWindow P D i |
    HasTrueCofinality (frame b U) (length (f D i))}
  have hv (i) (U) (hm : U ∈ Q i) := v.cut i U hm.1.1
  refine ⟨f D,Q,hf.valid D,⟨hv,?_,?_⟩,fun _ _ hm => hm.1.1,fun _ _ hm => hm.2⟩
  · intro i U hc
    exact ⟨v.window (hc.enlarge fun _ hh => hh.1),
      h.closed hc (fun _ hh => (hv _ _ hh).ultra) fun _ hh => hh.2⟩
  intro T ht
  refine stationary_mono ?_ (hs T ht)
  rintro i ⟨hi,he⟩
  obtain ⟨U,hm,hw⟩ := (hf.greatest _ i hi).1
  rw [he] at hw
  exact ⟨U,⟨clubWindow_mono inter_subset_left hm,hw⟩,
    U.eventually_mono hm.2 fun _ h' => h'.2⟩

end InfinitaryCombinatorics.PCF

/-!
# All club restrictions define a single family of large sets of receiving cuts
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k b : Point δ → Cardinal.{u}}
  {C E H S T X Y D Z : Set (Point δ)} {J U V : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {a m n r d : ℕ}
  {i p j : Point δ} {P Q : Point δ → Set (Ideal (Point δ))}
  {𝒜 : Set (Ideal (Point δ))}

def clubStress (P : Point δ → Set (Ideal (Point δ))) (D : Set (Point δ)) : Set (Point δ) :=
  D ∩ clubSites P D

theorem clubStress_mono (h : T ⊆ D) : clubStress P T ⊆ clubStress P D := by
  rintro i ⟨hi,U,hu⟩
  exact ⟨h hi,U,clubWindow_mono h hu⟩

theorem ClubPressure.diagonal (v : ClubPressure E P)
    {A : Point δ → Set (Point δ)} (hm : i ∈ clubStress P (DiagonalInter A))
    (hj : j < i) : i ∈ clubStress P (A j) := by
  obtain ⟨hi,U,hU,hD⟩ := hm
  refine ⟨diagonalInter_mem hi hj,U,hU,?_⟩
  exact U.eventually_mono (U.eventually_and hD ((v.cut i U hU).finalSeg j hj))
    fun _ h' => diagonalInter_mem h'.1 h'.2

def StressSmall (P : Point δ → Set (Ideal (Point δ))) (s : Point δ → Prop) : Prop :=
  ∃ D, IsClub D ∧ ∀ i ∈ clubStress P D, ¬s i

end InfinitaryCombinatorics.PCF

/-!
# The dual ideal of persistent scores is proper and contains the nonstationary ideal
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k b : Point δ → Cardinal.{u}}
  {C E H S T X Y D Z : Set (Point δ)} {J U V : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {a m n r d : ℕ}
  {i p j : Point δ} {P Q : Point δ → Set (Ideal (Point δ))}
  {𝒜 : Set (Ideal (Point δ))}

def pressureIdeal (P : Point δ → Set (Ideal (Point δ))) (hd : δ.IsRegular) (hu : ℵ₀ < δ) :
    Ideal (Point δ) where
  Small := StressSmall P
  empty_small := ⟨univ,IsClub.univ,fun _ _ => id⟩
  subset_small := by
    rintro s t ⟨D,hD,h⟩ hsub
    exact ⟨D,hD,fun i hi hh => h i hi (hsub i hh)⟩
  union_small := by
    rintro s t ⟨D,hD,h₁⟩ ⟨Q,hQ,h₂⟩
    letI := Cardinal.noMaxOrder hd.aleph0_le
    have hco := cof_ord_toType_ne_aleph0_of_isRegular_of_aleph0_lt hd hu
    refine ⟨D ∩ Q,hD.inter hco hQ,?_⟩
    rintro i hi (hs | ht)
    · exact h₁ i (clubStress_mono inter_subset_left hi) hs
    exact h₂ i (clubStress_mono inter_subset_right hi) ht

theorem ClubPressure.proper (v : ClubPressure E P) (hd : δ.IsRegular) (hu : ℵ₀ < δ) :
    (pressureIdeal P hd hu).IsProper := by
  rintro ⟨D,hD,h⟩
  obtain ⟨i,hi,hi'⟩ := v.many D hD _ hD
  exact h i ⟨hi',hi⟩ trivial

theorem pressureIdeal.stress (P : Point δ → Set (Ideal (Point δ)))
    (hd : δ.IsRegular) (hu : ℵ₀ < δ) (hD : IsClub D) :
    (pressureIdeal P hd hu).Eventually (· ∈ (clubStress P D)) :=
  ⟨D,hD,fun _ h hn => hn h⟩

end InfinitaryCombinatorics.PCF

/-!
# Normality and inclusion for nested families of cut laws
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k b : Point δ → Cardinal.{u}}
  {C E H S T X Y D Z : Set (Point δ)} {J U V : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {a m n r d : ℕ}
  {i p j : Point δ} {P Q : Point δ → Set (Ideal (Point δ))}
  {𝒜 : Set (Ideal (Point δ))}

theorem ClubPressure.normal (v : ClubPressure E P) (hd : δ.IsRegular) (hu : ℵ₀ < δ) :
    IsNormalIdeal (pressureIdeal P hd hu) := by
  letI := Cardinal.noMaxOrder hd.aleph0_le
  have hco := cof_ord_toType_ne_aleph0_of_isRegular_of_aleph0_lt hd hu
  constructor
  · intro A hA
    change ∀ j, StressSmall P (· ∈ (A j)) at hA
    unfold StressSmall at hA
    choose D hD hv using hA
    refine ⟨DiagonalInter D,diagonalClubHypothesis_of_small_initial_segments hco
      (smallInitialSegments_ord_toType_of_isRegular hd) D hD,?_⟩
    rintro i hi ⟨j,hj,h⟩
    exact hv j i (v.diagonal hi hj) h
  rintro S ⟨D,hD,h⟩
  exact ⟨D,hD,fun i hi => h i hi.1⟩

theorem pressureIdeal.mono (hd : δ.IsRegular) (hu : ℵ₀ < δ)
    (h : ∀ i, Q i ⊆ P i) :
    (pressureIdeal P hd hu).Le (pressureIdeal Q hd hu) := by
  rintro A ⟨D,hD,hA⟩
  refine ⟨D,hD,?_⟩
  rintro i ⟨hi,U,hU,hU'⟩
  exact hA i ⟨hi,U,h i hU,hU'⟩

end InfinitaryCombinatorics.PCF

/-!
# Survival under any single club thinning of the original source
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k b : Point δ → Cardinal.{u}}
  {C E H S T X Y D Z : Set (Point δ)} {J U V : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {a m n r d : ℕ}
  {i p j : Point δ} {P Q : Point δ → Set (Ideal (Point δ))}
  {𝒜 : Set (Ideal (Point δ))}

theorem TracePlateau.contact_many (q : TracePlateau k μ G E d)
    (h : CutRowData k μ G C) (hd : δ.IsRegular) (hC : IsClub C)
    (hf : FiniteRowClub k μ) (he : ∀ ξ < μ, ∃ i, ξ < k i)
    (hbad : ¬ OmegaOneClub k μ) (hD : IsClub D) :
    ∃ a ≥ d, PcfProject.Stationary (clubSites (HighContact k E a) D) := by
  letI := Cardinal.noMaxOrder hd.aleph0_le
  have hco := cof_ord_toType_ne_aleph0_of_isRegular_of_aleph0_lt hd h.uncountable
  have hS := q.restrict (stationary_inter_isClub hco q.stationary hD) inter_subset_left
  obtain ⟨a,H,hs,_,hc,hw⟩ := hS.shared_family h hd hC hf he hbad
  refine ⟨max a d,le_max_right _ _,stationary_mono ?_ hs⟩
  intro i hi
  obtain ⟨X,hX,_,hl,hv⟩ := hw {i} (singleton_subset_iff.mpr hi)
    (singleton_nonempty i) (countable_singleton i)
  obtain ⟨U,hU⟩ := prefix_cut_exists (hl (mem_singleton i))
  refine ⟨U,HighContact.mono (le_max_left a d) ⟨hU.enlarge (hX.trans inter_subset_left),
    hc i hi,hv i (mem_singleton i) U hU⟩,?_⟩
  exact U.eventually_mono hU.sites fun _ h' => (hX h'.1).2

end InfinitaryCombinatorics.PCF

/-!
# Fix the finite-row threshold before the global clubs and all outer laws
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k b : Point δ → Cardinal.{u}}
  {C E H S T X Y D Z : Set (Point δ)} {J U V : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {a m n r d : ℕ}
  {i p j : Point δ} {P Q : Point δ → Set (Ideal (Point δ))}
  {𝒜 : Set (Ideal (Point δ))}

theorem TracePlateau.contact_pressure (q : TracePlateau k μ G E d)
    (h : CutRowData k μ G C) (hd : δ.IsRegular) (hC : IsClub C)
    (hf : FiniteRowClub k μ) (he : ∀ ξ < μ, ∃ i, ξ < k i)
    (hbad : ¬ OmegaOneClub k μ) :
    ∃ a ≥ d, ClubPressure E (HighContact k E a) := by
  classical
  by_contra hn
  have haux (n : ℕ) : ∃ D, IsClub D ∧
      ¬PcfProject.Stationary (clubSites (HighContact k E (max n d)) D) := by
    by_contra hno
    refine hn ⟨max n d,le_max_right _ _,fun _ _ hw => hw.1,
      fun _ _ h' => q.contact_cluster h (le_max_right _ _) h',fun D hD => ?_⟩
    exact Classical.byContradiction fun h' => hno ⟨D,hD,h'⟩
  choose D hD hns using haux
  obtain ⟨a,ha,hs⟩ := q.contact_many h hd hC hf he hbad (cut_countable_club hd h.uncountable hD)
  apply hns a
  rw [max_eq_left ha]
  refine stationary_mono ?_ hs
  rintro i ⟨U,hU⟩
  exact ⟨U,clubWindow_mono (iInter_subset D a) hU⟩

end InfinitaryCombinatorics.PCF

/-!
# High simultaneous club pressure from the original failure, on any prescribed stationary trace
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k b : Point δ → Cardinal.{u}}
  {C E H S T X Y D Z : Set (Point δ)} {J U V : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {a m n r d : ℕ}
  {i p j : Point δ} {P Q : Point δ → Set (Ideal (Point δ))}
  {𝒜 : Set (Ideal (Point δ))}

theorem FiniteRowClub.high_pressure (hf : FiniteRowClub k μ)
    (hm : μ.IsSingular) (hd : δ.IsRegular) (hu : ℵ₀ < δ)
    (hk : ∀ i, δ < k i) (hb : ∀ i, k i < μ)
    (hg : StrictMono k) (hc : ContinuousBelow k)
    (he : ∀ ξ < μ, ∃ i, ξ < k i)
    (hw : ∀ i, pseudopower (omegaStep (k i)) = Order.succ (omegaStep (k i)))
    (hbad : ¬ OmegaOneClub k μ) (hS : PcfProject.Stationary S) :
    ∃ C E G d a, E ⊆ S ∧ CutRowData k μ G C ∧ TracePlateau k μ G E d ∧
      d ≤ a ∧ ClubPressure E (HighContact k E a) := by
  obtain ⟨C,_,_,G,_,_,_,L⟩ := hf.receiver_data hm hd hu hk hb hg hc hw IsClub.univ
  have h := L.cutRowData hm hu hk hb hg hc hw
  obtain ⟨E,hE,d,q⟩ := hf.trace_plateau hd hu hk hg hc hw h.system hS
  obtain ⟨a,ha,hp⟩ := q.contact_pressure h hd L.ambient hf he hbad
  exact ⟨C,E,G,d,a,hE,h,q,ha,hp⟩

end InfinitaryCombinatorics.PCF

/-!
# One nested system of cuts for all finite initial lists of products
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k b : Point δ → Cardinal.{u}}
  {C E H S T X Y D Z : Set (Point δ)} {J U V : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {a m n r d : ℕ}
  {i p j : Point δ} {P Q : Point δ → Set (Ideal (Point δ))}
  {𝒜 : Set (Ideal (Point δ))}
  {s : ℕ → Point δ → Cardinal.{u}}
  {W : ℕ → Point δ → Set (Ideal (Point δ))} {f : ℕ → Cardinal.{u}}

/-- The values for any finite initial list are realized jointly by
every law in the corresponding stage, not by a row-dependent law. -/
structure ClubScoreTower (k : Point δ → Cardinal.{u}) (E : Set (Point δ))
    (P : Point δ → Set (Ideal (Point δ))) (s : ℕ → Point δ → Cardinal.{u})
    (W : ℕ → Point δ → Set (Ideal (Point δ))) : Prop where
  zero : W 0 = P
  pressure : ∀ n, ClubPressure E (W n)
  shrink : ∀ n i, W (n+1) i ⊆ W n i
  scores : ∀ n, ClubReading (s n)
  reads : ∀ n i U, U ∈ W (n+1) i →
    HasTrueCofinality (frame (horizontalRow k n) U) (length (s n i))

theorem ClubPressure.tower (v : ClubPressure E P)
    (h : CutRowData k μ G C) (hd : δ.IsRegular) :
    ∃ s W, ClubScoreTower k E P s W := by
  classical
  let A := {Q : Point δ → Set (Ideal (Point δ)) // ClubPressure E Q}
  have step (n : ℕ) (X : A) : ∃ (z : Point δ → Cardinal.{u}) (Y : A),
      ClubReading z ∧ (∀ i, Y.val i ⊆ X.val i) ∧
      ∀ i U, U ∈ Y.val i → HasTrueCofinality (frame (horizontalRow k n) U) (length (z i)) := by
    obtain ⟨z,Y,hz,hY,he,hr⟩ := X.property.score (h.reading n) hd h.uncountable
    exact ⟨z,⟨Y,hY⟩,hz,he,hr⟩
  choose z g hz he hr using step
  let S : ℕ → A := Nat.rec ⟨P,v⟩ g
  exact ⟨fun n => z n (S n),fun n => (S n).val,rfl,fun n => (S n).property,
    fun n => he n (S n),fun n => hz n (S n),fun n => hr n (S n)⟩

theorem ClubScoreTower.nested (w : ClubScoreTower k E P s W)
    (h : m ≤ n) (i : Point δ) : W n i ⊆ W m i := by
  induction h with
  | refl => exact Subset.rfl
  | step _ ih => exact (w.shrink _ i).trans ih

end InfinitaryCombinatorics.PCF

/-!
# The union of finite-stage normal ideals is proper
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k b : Point δ → Cardinal.{u}}
  {C E H S T X Y D Z : Set (Point δ)} {J U V : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {a m n r d : ℕ}
  {i p j : Point δ} {P Q : Point δ → Set (Ideal (Point δ))}
  {𝒜 : Set (Ideal (Point δ))}
  {s : ℕ → Point δ → Cardinal.{u}}
  {W : ℕ → Point δ → Set (Ideal (Point δ))} {f : ℕ → Cardinal.{u}}

theorem ClubScoreTower.increasing (w : ClubScoreTower k E P s W)
    (hd : δ.IsRegular) (hu : ℵ₀ < δ) (hm : m ≤ n) :
    (pressureIdeal (W m) hd hu).Le (pressureIdeal (W n) hd hu) :=
  pressureIdeal.mono hd hu (w.nested hm)

/-- No countable completeness or normality of this union is used or asserted. -/
def ClubScoreTower.join (w : ClubScoreTower k E P s W)
    (hd : δ.IsRegular) (hu : ℵ₀ < δ) : Ideal (Point δ) where
  Small := fun A => ∃ n, (pressureIdeal (W n) hd hu).Small A
  empty_small := ⟨0,(pressureIdeal (W 0) hd hu).empty_small⟩
  subset_small := by
    rintro A B ⟨n,h⟩ h'
    exact ⟨n,(pressureIdeal (W n) hd hu).subset_small h h'⟩
  union_small := by
    rintro A B ⟨m,hm⟩ ⟨n,hn⟩
    exact ⟨max m n,(pressureIdeal (W (max m n)) hd hu).union_small
      (w.increasing hd hu (le_max_left m n) A hm)
      (w.increasing hd hu (le_max_right m n) B hn)⟩

theorem ClubScoreTower.proper (w : ClubScoreTower k E P s W)
    (hd : δ.IsRegular) (hu : ℵ₀ < δ) : (w.join hd hu).IsProper := by
  rintro ⟨m,h⟩
  exact (w.pressure m).proper hd hu h

theorem ClubScoreTower.stage (w : ClubScoreTower k E P s W)
    (hd : δ.IsRegular) (hu : ℵ₀ < δ) (n : ℕ) :
    (pressureIdeal (W n) hd hu).Le (w.join hd hu) :=
  fun _ h => ⟨n,h⟩

end InfinitaryCombinatorics.PCF

/-!
# Transfer true cofinalities through an explicit sum with an almost-everywhere inner profile
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k b : Point δ → Cardinal.{u}}
  {C E H S T X Y D Z : Set (Point δ)} {J U V : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {a m n r d : ℕ}
  {i p j : Point δ} {P Q : Point δ → Set (Ideal (Point δ))}
  {𝒜 : Set (Ideal (Point δ))}
  {s : ℕ → Point δ → Cardinal.{u}}
  {W : ℕ → Point δ → Set (Ideal (Point δ))} {f : ℕ → Cardinal.{u}}

/-- Each finite-stage solution extends any prescribed club and sees
the prescribed stationary source. The incoming ultrafilter need not
be normal. -/
theorem ClubPressure.lift (v : ClubPressure E P) (hd : δ.IsRegular) (hu : ℵ₀ < δ)
    (hU : U.IsUltrafilterDual) (hle : (pressureIdeal P hd hu).Le U) (hD : IsClub D) :
    ∃ Y : Point δ → Ideal (Point δ), (∀ i, (Y i).IsUltrafilterDual) ∧
      U.Eventually (fun i => Y i ∈ P i) ∧ (U.fubini Y).Eventually (· ∈ (E ∩ D : Set _)) := by
  classical
  have aux (i : Point δ) : ∃ V : Ideal (Point δ), V.IsUltrafilterDual ∧
      (i ∈ clubStress P D → V ∈ clubWindow P D i) := by
    by_cases hi : i ∈ clubStress P D
    · obtain ⟨V,hV⟩ := hi.2
      exact ⟨V,(v.cut _ _ hV.1).ultra,fun _ => hV⟩
    exact ⟨U,hU,fun hh => (hi hh).elim⟩
  choose Y hY h' using aux
  have hs : U.Eventually (· ∈ (clubStress P D)) := hle _ (pressureIdeal.stress P hd hu hD)
  refine ⟨Y,hY,U.eventually_mono hs (fun i hi => (h' i hi).1),?_⟩
  apply (Ideal.fubini_eventually_iff U Y _).mpr
  apply U.eventually_mono hs
  intro i hi
  have hl := h' i hi
  exact (Y i).eventually_mono ((Y i).eventually_and (v.cut _ _ hl.1).sites hl.2)
    fun _ hx => ⟨hx.1.1,hx.2⟩

end InfinitaryCombinatorics.PCF

/-!
# One marginal law per finite list of score equations and prescribed club
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k b : Point δ → Cardinal.{u}}
  {C E H S T X Y D Z : Set (Point δ)} {J U V : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {a m n r d : ℕ}
  {i p j : Point δ} {P Q : Point δ → Set (Ideal (Point δ))}
  {𝒜 : Set (Ideal (Point δ))}
  {s : ℕ → Point δ → Cardinal.{u}}
  {W : ℕ → Point δ → Set (Ideal (Point δ))} {f : ℕ → Cardinal.{u}}

def ClubScoreTest (k : Point δ → Cardinal.{u}) (E : Set (Point δ))
    (f : ℕ → Cardinal.{u}) (n : ℕ) (D : Set (Point δ)) :
    Set (Ideal (Point δ)) :=
  {V | V.IsUltrafilterDual ∧ V.Eventually (· ∈ (E ∩ D : Set _)) ∧
    ∀ m < n, HasTrueCofinality (frame (horizontalRow k m) V) (length (f m))}

theorem ClubScoreTower.test (w : ClubScoreTower k E P s W) (h : CutRowData k μ G C)
    (hd : δ.IsRegular) (hU : U.IsUltrafilterDual)
    (he : (pressureIdeal (W n) hd h.uncountable).Le U)
    (ht : ∀ m < n, HasTrueCofinality (frame (s m) U) (length (f m)))
    (hD : IsClub D) : (ClubScoreTest k E f n D).Nonempty := by
  obtain ⟨Y,hy,hl,hv⟩ := (w.pressure n).lift hd h.uncountable hU he hD
  refine ⟨_,hU.fubini Y hy,hv,fun m hm => ?_⟩
  exact (h.reading m).sum (w.scores m) hU hy
    (U.eventually_mono hl fun i hi => w.reads m i (Y i) (w.nested hm i hi)) (ht m hm)

theorem ClubScoreTest.mono (hle : m ≤ n) (h : D ⊆ T) :
    ClubScoreTest k E f n D ⊆ ClubScoreTest k E f m T := by
  rintro V ⟨hv,he,ht⟩
  exact ⟨hv,V.eventually_mono he fun _ hi => ⟨hi.1,h hi.2⟩,fun _ hn => ht _ (hn.trans_le hle)⟩

end InfinitaryCombinatorics.PCF

/-!
# Retain all the clubs and all the scores in one original law
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k b : Point δ → Cardinal.{u}}
  {C E H S T X Y D Z : Set (Point δ)} {J U V : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {a m n r d : ℕ}
  {i p j : Point δ} {P Q : Point δ → Set (Ideal (Point δ))}
  {𝒜 : Set (Ideal (Point δ))}
  {s : ℕ → Point δ → Cardinal.{u}}
  {W : ℕ → Point δ → Set (Ideal (Point δ))} {f : ℕ → Cardinal.{u}}

structure GlobalScoreLaw (k : Point δ → Cardinal.{u}) (E : Set (Point δ))
    (V : Ideal (Point δ)) (f : ℕ → Cardinal.{u}) : Prop where
  ultra : V.IsUltrafilterDual
  source : V.Eventually (· ∈ E)
  clubs : ∀ D, IsClub D → V.Eventually (· ∈ D)
  actual : ∀ n, HasTrueCofinality (frame (horizontalRow k n) V) (length (f n))

theorem global_score_law (h : CutRowData k μ G C) (hd : δ.IsRegular)
    (hg : ∀ n D, IsClub D → (ClubScoreTest k E f n D).Nonempty) :
    ∃ V, GlobalScoreLaw k E V f := by
  letI := Cardinal.noMaxOrder hd.aleph0_le
  have hco := cof_ord_toType_ne_aleph0_of_isRegular_of_aleph0_lt hd h.uncountable
  let A := ℕ × {D : Set (Point δ) // IsClub D}
  let B (p : A) := ClubScoreTest k E f p.1 p.2.val
  let p₀ : A := (0,⟨univ,IsClub.univ⟩)
  have hu (p : A) : ∃ V ∈ B p, V.IsUltrafilterDual := by
    obtain ⟨V,hV⟩ := hg p.1 _ p.2.property
    exact ⟨V,hV,hV.1⟩
  have he (p q : A) : ∃ t, B t ⊆ B p ∧ B t ⊆ B q :=
    ⟨(max p.1 q.1,⟨_,p.2.property.inter hco q.2.property⟩),
      ClubScoreTest.mono (le_max_left _ _) inter_subset_left,
      ClubScoreTest.mono (le_max_right _ _) inter_subset_right⟩
  obtain ⟨V,hV⟩ := law_cluster_of_directed ⟨p₀⟩ hu he
  refine ⟨V,(hV p₀).ultra,?_,?_,?_⟩
  · exact (hV p₀).retain fun U hU => U.eventually_mono hU.2.1 fun _ hi => hi.1
  · intro D hD
    exact (hV (0,⟨D,hD⟩)).retain fun U hU => U.eventually_mono hU.2.1 fun _ hi => hi.2
  intro n
  exact (h.reading n).closed (hV (n+1,p₀.2)) (fun _ hu => hu.1)
    (fun _ hu => hu.2.2 n (lt_add_one _))

end InfinitaryCombinatorics.PCF

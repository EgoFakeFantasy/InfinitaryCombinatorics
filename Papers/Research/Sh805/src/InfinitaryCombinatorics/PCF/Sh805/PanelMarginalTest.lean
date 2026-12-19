import InfinitaryCombinatorics.PCF.Sh805.FinitePanels
import InfinitaryCombinatorics.PCF.Sh805.HeightLawFamily

/-!
# All the local hats are a single finite test on the original array
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {C E D T S : Set (Point δ)}
  {U V J : Ideal (Point δ)} {P : Point δ → Set (Ideal (Point δ))}
  {i j : Point δ} {d a b n : ℕ} {hd : δ.IsRegular} {hu : ℵ₀ < δ}
  {K : Ideal (CutFiber P)} {x : CutFiber P}

theorem CutRowData.hats_finite (h : CutRowData k μ G C) (i : Point δ) :
    ∃ R : Finset ℕ, ∀ x, x ∈ cutHats k G i ↔ ∃ n ∈ R, x ∈ G (horizontalRow k n i) := by
  obtain ⟨d,hd⟩ := omegaStep_tail (h.aleph i) (rowArray_regular h.aleph)
    (rowArray_progressive h.aleph h.size) (h.vertical i)
    (r := fun n => (i,n+1)) (fun _ => rfl) (h.system.generates _)
  refine ⟨Finset.range (d+1),fun x => ⟨?_,fun ⟨n,_,hx⟩ => ⟨n,hx⟩⟩⟩
  rintro ⟨_|n,hx⟩
  · exact ⟨0,Finset.mem_range.mpr (Nat.succ_pos _),hx⟩
  rcases lt_or_ge n d with hn|hn
  · exact ⟨n+1,Finset.mem_range.mpr (Nat.succ_lt_succ hn),hx⟩
  exact ⟨0,Finset.mem_range.mpr (Nat.succ_pos _),h.system.transitive _ _ (hd _ hn) hx⟩

end InfinitaryCombinatorics.PCF

/-!
# A single vertical hat suffices once the actual cutoff is reached
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {C E D T S : Set (Point δ)}
  {U V J : Ideal (Point δ)} {P : Point δ → Set (Ideal (Point δ))}
  {i j : Point δ} {d a b n : ℕ} {hd : δ.IsRegular} {hu : ℵ₀ < δ}
  {K : Ideal (CutFiber P)} {x : CutFiber P}
  {H : Point δ → ℕ → Point δ → Prop}
  {R : Set (Point δ)} {l : Point δ} {s : Point δ → Point δ}
def missesTerminal (k : Point δ → Cardinal.{u})
    (G : Cardinal.{u} → Set (Point δ × ℕ)) (i : Point δ) (n : ℕ) (j : Point δ) : Prop :=
  (j,n+1) ∉ G (horizontalRow k 0 i)

theorem CutRowData.single_panel_iff (h : CutRowData k μ G C)
    (q : TracePlateau k μ G E d) (hd : δ.IsRegular) (ha : d ≤ a) (hp : 0 < a)
    (hi : ∀ r ≥ a, (i,r+1) ∈ G (horizontalRow k 0 i)) (T : Set (Point δ)) :
    (∀ b, i ∈ panelSites E (missesTerminal k G) a b T) ↔
      ∃ U, CutLaw E i U ∧ U.Eventually (· ∈ T) ∧ ∃ τ, FullRowsOn k U i a τ := by
  rw [panelSites_iff]
  constructor
  · rintro ⟨U,w,ht,hs⟩
    refine ⟨U,w,ht,(h.full_iff q hd ha hp w).mpr ?_⟩
    intro n hn
    obtain ⟨ν,_,hv⟩ := (h.reading (n+1)).realize w.ultra
    apply (h.jump_hat_iff q hd w (hp.trans_le hn) hv).mp
    refine le_of_not_gt fun hh => ?_
    have he := h.single_hat_of_short q hd w hv hh (fun _ hl => hi _ (hn.trans hl))
    exact w.ultra.1.not_eventually_of_forall_not (fun _ hj => hj.1 hj.2)
      (U.eventually_and (hs n hn) he)
  rintro ⟨U,w,ht,hs⟩
  exact ⟨U,w,ht,fun n hn => U.eventually_mono
    ((h.full_iff q hd ha hp w).mp hs n hn) fun _ hj hx => hj ⟨0,hx⟩⟩

theorem CutRowData.terminal_panel (h : CutRowData k μ G C)
    (q : TracePlateau k μ G E d) (hd : δ.IsRegular) (i : Point δ) :
    ∃ b, ∀ a ≥ b, ∀ T : Set (Point δ),
      (∀ r, i ∈ panelSites E (missesTerminal k G) a r T) ↔
        ∃ U, CutLaw E i U ∧ U.Eventually (· ∈ T) ∧ ∃ τ, FullRowsOn k U i a τ := by
  obtain ⟨l,hl⟩ := omegaStep_tail (h.aleph i) (rowArray_regular h.aleph)
    (rowArray_progressive h.aleph h.size) (h.vertical i)
    (r := fun n => (i,n+1)) (fun _ => rfl) (h.system.generates _)
  refine ⟨max (max d 1) l,fun a ha => h.single_panel_iff q hd
    (le_of_max_le_left (le_of_max_le_left ha))
    (le_of_max_le_right (le_of_max_le_left ha)) ?_⟩
  exact fun n hn => hl n ((le_of_max_le_right ha).trans hn)

end InfinitaryCombinatorics.PCF

/-!
# The whole fiber over an arbitrary prescribed outer site ideal
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {C E D T S : Set (Point δ)}
  {U V J : Ideal (Point δ)} {P : Point δ → Set (Ideal (Point δ))}
  {i j : Point δ} {d a b n : ℕ} {hd : δ.IsRegular} {hu : ℵ₀ < δ}
  {K : Ideal (CutFiber P)} {x : CutFiber P}
def siteCylinder (P : Point δ → Set (Ideal (Point δ))) (J : Ideal (Point δ)) :
    Ideal (CutFiber P) where
  Small A := J.Small fun i => ∃ U, ∃ h : U ∈ P i, A ⟨(i,U),h⟩
  empty_small := J.subset_small J.empty_small fun _ ⟨_,_,h⟩ => h
  subset_small := by
    rintro A B hh hsub
    exact J.subset_small hh fun _ ⟨U,hU,h⟩ => ⟨U,hU,hsub _ h⟩
  union_small := by
    rintro A B ha hb
    refine J.subset_small (J.union_small ha hb) ?_
    rintro _ ⟨U,hU,(h|h)⟩
    · exact Or.inl ⟨U,hU,h⟩
    exact Or.inr ⟨U,hU,h⟩

theorem siteCylinder.above (P : Point δ → Set (Ideal (Point δ))) (J : Ideal (Point δ)) :
    J.Le ((siteCylinder P J).pushforward CutFiber.site) :=
  fun _ ha => J.subset_small ha fun _ ⟨_,_,ht⟩ => ht

theorem siteCylinder.minimal (h : J.Le (K.pushforward CutFiber.site)) :
    (siteCylinder P J).Le K := by
  intro A ha
  exact K.subset_small (h _ ha) fun x hx => ⟨x.law,x.valid,hx⟩

theorem siteCylinder.shadow (w : ClubPressure E P) (J : Ideal (Point δ))
    (T : Set (Point δ)) :
    ((siteCylinder P J).fubini CutFiber.law).Small (· ∈ T) ↔ J.Small (· ∈ (clubSites P T)) := by
  constructor
  · intro hh
    refine J.subset_small hh ?_
    rintro i ⟨U,hU,h⟩
    exact ⟨U,hU,fun hs => ((w.cut i U hU).ultra.small_iff_not_eventually _).mp hs h⟩
  intro hh
  refine J.subset_small hh ?_
  rintro i ⟨U,hU,h⟩
  exact ⟨U,hU,((w.cut i U hU).ultra.small_or_compl_small (· ∈ T)).resolve_left h⟩

end InfinitaryCombinatorics.PCF

/-!
# Positive and large tests for two exact prescribed marginals
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {C E D T S : Set (Point δ)}
  {U V J : Ideal (Point δ)} {P : Point δ → Set (Ideal (Point δ))}
  {i j : Point δ} {d a b n : ℕ} {hd : δ.IsRegular} {hu : ℵ₀ < δ}
  {K : Ideal (CutFiber P)} {x : CutFiber P}
/-- Both directions are needed for proper laws. The first tests all
positive source sets. The second tests all co-large source sets. -/
structure MarginalGate (R : Set (Point δ) → Set (Point δ))
    (J V : Ideal (Point δ)) : Prop where
  reflects : ∀ T : Set (Point δ), J.Small (· ∈ (R T)) → V.Small (· ∈ T)
  carries : ∀ T : Set (Point δ), V.Eventually (· ∈ T) → J.Eventually (· ∈ (R T))

theorem MarginalGate.source (g : MarginalGate (clubSites P) J V)
    (w : ClubPressure E P) :
    ((siteCylinder P J).fubini CutFiber.law).Le V :=
  fun T hh => g.reflects (setOf T) ((siteCylinder.shadow w J (setOf T)).mp hh)

theorem MarginalGate.site (g : MarginalGate (clubSites P) J V) :
    (sumDemand (siteCylinder P J) CutFiber.law V).pushforward CutFiber.site = J := by
  refine Ideal.ext fun A => ⟨?_,?_⟩
  · rintro ⟨T,hT,hh⟩
    refine J.subset_small (J.union_small hh (g.carries (setOf T) hT)) ?_
    intro i hi
    by_cases hl : i ∈ clubSites P (setOf T)
    · obtain ⟨U,hU,he⟩ := hl
      exact Or.inl ⟨U,hU,hi,he⟩
    exact Or.inr hl
  exact fun ha => sumDemand.above _ _ _ _ (siteCylinder.above P J _ ha)

theorem MarginalGate.necessary (w : ClubPressure E P)
    (h₁ : K.pushforward CutFiber.site = J) (h₂ : K.fubini CutFiber.law = V) :
    MarginalGate (clubSites P) J V := by
  constructor
  · intro T ht
    rw [← h₂]
    exact fubini_above (siteCylinder.minimal (K := K) (J := J)
      (by rw [h₁]; exact fun _ hh => hh)) CutFiber.law _ ((siteCylinder.shadow w J T).mpr ht)
  intro T ht
  rw [← h₁]
  rw [← h₂] at ht
  exact K.eventually_mono ((Ideal.fubini_eventually_iff _ _ _).mp ht)
    fun x hx => ⟨x.law,x.valid,hx⟩

end InfinitaryCombinatorics.PCF

/-!
# Exact lift of both full marginals, on the same space of actual laws
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {C E D T S : Set (Point δ)}
  {U V J : Ideal (Point δ)} {P : Point δ → Set (Ideal (Point δ))}
  {i j : Point δ} {d a b n : ℕ} {hd : δ.IsRegular} {hu : ℵ₀ < δ}
  {K : Ideal (CutFiber P)} {x : CutFiber P}
theorem ClubPressure.joint_iff (w : ClubPressure E P) (hv : V.IsProper) :
    (∃ K : Ideal (CutFiber P), K.IsProper ∧ K.pushforward CutFiber.site = J ∧
      K.fubini CutFiber.law = V) ↔ MarginalGate (clubSites P) J V := by
  refine ⟨fun ⟨_,_,h₁,h₂⟩ => MarginalGate.necessary w h₁ h₂,fun g => ?_⟩
  have hr (x : CutFiber P) := (x.cut w).ultra
  exact ⟨_,sumDemand.proper_left hr hv (g.source w),g.site,sumDemand.exact hr (g.source w)⟩

theorem MarginalGate.ultra_gate (P : Point δ → Set (Ideal (Point δ))) (hv : V.IsUltrafilterDual)
    (hj : J.IsProper) (h : ∀ T : Set (Point δ), V.Eventually (· ∈ T) → J.Eventually (· ∈ (clubSites P T))) :
    MarginalGate (clubSites P) J V := by
  refine ⟨?_,h⟩
  intro T ht
  apply (hv.small_or_compl_small (· ∈ T)).resolve_right
  intro hh
  exact hj.not_eventually_of_forall_not (fun _ hx => hx.2 hx.1)
    (J.eventually_and (h T hh) (show J.Eventually (fun i => i ∉ clubSites P T) from
      J.subset_small ht fun _ hx => not_not.mp hx))

theorem ClubPressure.joint_ultra_iff (w : ClubPressure E P)
    (hj : J.IsUltrafilterDual) (hv : V.IsUltrafilterDual) :
    (∃ K : Ideal (CutFiber P), K.IsUltrafilterDual ∧ K.pushforward CutFiber.site = J ∧
      K.fubini CutFiber.law = V) ↔
        ∀ T : Set (Point δ), V.Eventually (· ∈ T) → J.Eventually (· ∈ (clubSites P T)) := by
  refine ⟨fun ⟨_,_,h₁,h₂⟩ => (MarginalGate.necessary w h₁ h₂).carries,fun h => ?_⟩
  have hr (x : CutFiber P) := (x.cut w).ultra
  obtain ⟨Q,hQ,hq,hs⟩ := sumDemand.lift hr hv ((MarginalGate.ultra_gate P hv hj.1 h).source w)
  have hl := Ideal.le_trans (siteCylinder.above P J) (Ideal.pushforward_mono hq CutFiber.site)
  refine ⟨Q,hQ,Ideal.ext (fun T => ⟨?_,hl T⟩),hs⟩
  exact fun ht => (hj.small_or_compl_small T).resolve_right fun hn =>
    (hQ.pushforward CutFiber.site).not_small_and_compl_small T ⟨ht,hl _ hn⟩

end InfinitaryCombinatorics.PCF

/-!
# The exact joint lift retains the original club base whenever its marginals do
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {C E D T S : Set (Point δ)}
  {U V J : Ideal (Point δ)} {P : Point δ → Set (Ideal (Point δ))}
  {i j : Point δ} {d a b n : ℕ} {hd : δ.IsRegular} {hu : ℵ₀ < δ}
  {K : Ideal (CutFiber P)} {x : CutFiber P}
theorem cutFiberIdeal.le_of_sides
    (hs : (pointNS hd hu).Le (K.pushforward CutFiber.site))
    (ht : (pointNS hd hu).Le (K.fubini CutFiber.law)) :
    (cutFiberIdeal P hd hu).Le K := by
  rintro A ⟨D,hD,hh⟩
  have hns : (pointNS hd hu).Eventually (· ∈ D) := ⟨D,hD,fun _ hj hn => hn hj⟩
  have hl : K.Eventually (fun x => x.site ∈ D) := hs _ hns
  have hr : K.Eventually (fun x => x.law.Eventually (· ∈ D)) := ht _ hns
  exact K.subset_small (K.eventually_and hl hr) fun x hx hf => hh x hf hx

theorem ClubPressure.club_joint_iff (w : ClubPressure E P) (hv : V.IsProper)
    (hs : (pointNS hd hu).Le J) (ht : (pointNS hd hu).Le V) :
    (∃ K : Ideal (CutFiber P), K.IsProper ∧ (cutFiberIdeal P hd hu).Le K ∧
      K.pushforward CutFiber.site = J ∧ K.fubini CutFiber.law = V) ↔
      MarginalGate (clubSites P) J V := by
  refine ⟨fun ⟨_,_,_,h₁,h₂⟩ => MarginalGate.necessary w h₁ h₂,fun g => ?_⟩
  obtain ⟨K,hK,h₁,h₂⟩ := (w.joint_iff hv).mpr g
  exact ⟨K,hK,cutFiberIdeal.le_of_sides (by rw [h₁]; exact hs) (by rw [h₂]; exact ht),h₁,h₂⟩

end InfinitaryCombinatorics.PCF

/-!
# A simultaneous lift test entirely in finite original rows and explicit tails
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {C E D T S : Set (Point δ)}
  {U V J : Ideal (Point δ)} {P : Point δ → Set (Ideal (Point δ))}
  {i j : Point δ} {d a b n : ℕ} {hd : δ.IsRegular} {hu : ℵ₀ < δ}
  {K : Ideal (CutFiber P)} {x : CutFiber P}
theorem CutRowData.panel_joint_iff (h : CutRowData k μ G C)
    (q : TracePlateau k μ G E d) (ha : d ≤ a) (hp : 0 < a)
    (w : ClubPressure E (HighContact k E a))
    (hv : V.IsProper) (hs : (pointNS hd hu).Le J) (ht : (pointNS hd hu).Le V) :
    (∃ K : Ideal (CutFiber (HighContact k E a)), K.IsProper ∧
      (cutFiberIdeal (HighContact k E a) hd hu).Le K ∧
      K.pushforward CutFiber.site = J ∧ K.fubini CutFiber.law = V) ↔
      MarginalGate (panelFront E (missesHats k G) a) J V := by
  rw [w.club_joint_iff hv hs ht,funext (h.contact_sites q hd ha hp)]

theorem CutRowData.panel_ultra_iff (h : CutRowData k μ G C)
    (q : TracePlateau k μ G E d) (hd : δ.IsRegular) (ha : d ≤ a) (hp : 0 < a)
    (w : ClubPressure E (HighContact k E a))
    (hj : J.IsUltrafilterDual) (hv : V.IsUltrafilterDual) :
    (∃ K : Ideal (CutFiber (HighContact k E a)), K.IsUltrafilterDual ∧
      K.pushforward CutFiber.site = J ∧ K.fubini CutFiber.law = V) ↔
      ∀ T : Set (Point δ), V.Eventually (· ∈ T) →
        J.Eventually (· ∈ (panelFront E (missesHats k G) a T)) := by
  rw [w.joint_ultra_iff hj hv,funext (h.contact_sites q hd ha hp)]

end InfinitaryCombinatorics.PCF

/-!
# Even a changing finite family of genuine low-rank support sets cannot swallow a window
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {C E D T S : Set (Point δ)}
  {U V J : Ideal (Point δ)} {P : Point δ → Set (Ideal (Point δ))}
  {i j : Point δ} {d a b n : ℕ} {hd : δ.IsRegular} {hu : ℵ₀ < δ}
  {K : Ideal (CutFiber P)} {x : CutFiber P}

theorem JechSystem.cap (g : JechSystem (rowArray k) G) (h : τ ≤ horizontalRow k 0 i) :
    LowArrayCap k i (G τ) := by
  rintro ν ⟨U,hu,hs,ht⟩
  exact (g.tcf_le_of_mem hu ht ((hu.small_or_compl_small _).resolve_left hs)).trans h

theorem LowArrayCap.combine {F : Finset (Set (Point δ × ℕ))}
    (h : ∀ B ∈ F, LowArrayCap k i B) : LowArrayCap k i {x | ∃ B ∈ F, x ∈ B} := by
  rintro ν ⟨U,hu,hs,ht⟩
  obtain ⟨B,hB,h'⟩ := hu.exists_eventually_of_finset_cover (P := fun B x => x ∈ B)
    F ((hu.small_or_compl_small _).resolve_left hs)
  exact h B hB ν ⟨U,hu,fun hx => (hu.small_iff_not_eventually _).mp hx h',ht⟩

end InfinitaryCombinatorics.PCF

/-!
# The complete window front is independent of the generator family
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {C E D T S : Set (Point δ)}
  {U V J : Ideal (Point δ)} {P : Point δ → Set (Ideal (Point δ))}
  {i j : Point δ} {d a b n : ℕ} {hd : δ.IsRegular} {hu : ℵ₀ < δ}
  {K : Ideal (CutFiber P)} {x : CutFiber P}
def panelGap (k : Point δ → Cardinal.{u}) (E : Set (Point δ))
    (a : ℕ) (T : Set (Point δ)) : Set (Point δ) :=
  {i | Order.cof (Iio i) = ℵ₀ ∧ (∃ l, l < i) ∧ ¬ PanelCover k (E ∩ T) i a}

theorem CutRowData.cap_hats (h : CutRowData k μ G C) (i : Point δ) :
    LowArrayCap k i (cutHats k G i) := by
  classical
  obtain ⟨F,hF,hs⟩ := h.cut_test i
  have hc : ∀ B ∈ F.image G, LowArrayCap k i B := by
    intro B hB
    obtain ⟨ν,hν,rfl⟩ := Finset.mem_image.mp hB
    exact h.system.cap (hF _ hν)
  intro τ ht
  apply LowArrayCap.combine hc τ
  refine ht.mono ?_
  rintro x ⟨r,hr⟩
  obtain ⟨ν,hν,hx⟩ := hs r
  exact ⟨G ν,Finset.mem_image.mpr ⟨ν,hν,rfl⟩,hx hr⟩

theorem CutRowData.contact_gap (h : CutRowData k μ G C)
    (q : TracePlateau k μ G E d) (hd : δ.IsRegular) (ha : d ≤ a) (hp : 0 < a)
    (T : Set (Point δ)) :
    clubSites (HighContact k E a) T = panelGap k E a T := by
  ext i
  constructor
  · rintro ⟨U,⟨w,hi,τ,v⟩,ht⟩
    have ws : CutLaw (E ∩ T) i U := ⟨w.ultra,U.eventually_mono (U.eventually_and w.sites ht)
      (fun _ hj => ⟨⟨hj.1.1,hj.2⟩,hj.1.2⟩),w.finalSeg⟩
    refine ⟨hi,?_,v.no_panel h ws hp⟩
    by_contra hn
    exact w.ultra.1.not_eventually_of_forall_not (fun j hj => hn ⟨j,hj.2⟩) w.sites
  rw [h.contact_sites q hd ha hp]
  rintro ⟨hi,hl,hn⟩
  refine ⟨hi,fun b => ⟨hl,?_⟩⟩
  intro l hli
  by_contra h'
  refine hn ⟨b,l,hli,_,h.cap_hats i,?_⟩
  intro j hj hj' hi'
  by_contra hh
  exact h' ⟨j,hj.2,⟨hj.1,hi',fun n hn' hn'' hmem => hh ⟨n,hn',hn'',hmem⟩⟩,hj'⟩

end InfinitaryCombinatorics.PCF

/-!
# Prescribe both laws without mentioning the auxiliary smooth system
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {C E D T S : Set (Point δ)}
  {U V J : Ideal (Point δ)} {P : Point δ → Set (Ideal (Point δ))}
  {i j : Point δ} {d a b n : ℕ} {hd : δ.IsRegular} {hu : ℵ₀ < δ}
  {K : Ideal (CutFiber P)} {x : CutFiber P}
theorem CutRowData.joint_gap_iff (h : CutRowData k μ G C)
    (q : TracePlateau k μ G E d) (ha : d ≤ a) (hp : 0 < a)
    (w : ClubPressure E (HighContact k E a))
    (hv : V.IsProper) (hs : (pointNS hd hu).Le J) (ht : (pointNS hd hu).Le V) :
    (∃ K : Ideal (CutFiber (HighContact k E a)), K.IsProper ∧
      (cutFiberIdeal (HighContact k E a) hd hu).Le K ∧
      K.pushforward CutFiber.site = J ∧ K.fubini CutFiber.law = V) ↔
      MarginalGate (panelGap k E a) J V := by
  rw [w.club_joint_iff hv hs ht,funext (h.contact_gap q hd ha hp)]

theorem CutRowData.joint_gap_ultra_iff (h : CutRowData k μ G C)
    (q : TracePlateau k μ G E d) (hd : δ.IsRegular) (ha : d ≤ a) (hp : 0 < a)
    (w : ClubPressure E (HighContact k E a))
    (hj : J.IsUltrafilterDual) (hv : V.IsUltrafilterDual) :
    (∃ K : Ideal (CutFiber (HighContact k E a)), K.IsUltrafilterDual ∧
      K.pushforward CutFiber.site = J ∧ K.fubini CutFiber.law = V) ↔
      ∀ T : Set (Point δ), V.Eventually (· ∈ T) → J.Eventually (· ∈ (panelGap k E a T)) := by
  rw [w.joint_ultra_iff hj hv,funext (h.contact_gap q hd ha hp)]

end InfinitaryCombinatorics.PCF

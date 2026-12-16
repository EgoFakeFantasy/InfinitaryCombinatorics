import InfinitaryCombinatorics.PCF.Sh805.PersistentFloorSaturation

/-!
# Joint reflection of terminal and finite generator tests
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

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
  {s₀ : ℕ → Point δ} {κ : Cardinal.{u}} {R₀ : Set (Point δ)}
/-- Each possible generator hit at the receiving law must already occur
at the emitting site. Here row zero is the terminal row. -/
structure ReflectingSiteLaw (μ : Cardinal.{u}) (B : Cardinal.{u} → Set (Point δ × ℕ))
    (C : Set (Point δ)) (i j : Point δ) (W : Ideal (Point δ)) : Prop where
  cut : CutLaw C i W
  reflect : ∀ n : ℕ, ∀ γ < μ, (W.Eventually fun t => (t,n) ∈ B γ) → (j,n) ∈ B γ

theorem ReflectingSiteLaw.enlarge (h : ReflectingSiteLaw μ B C i j W) (hc : C ⊆ D) :
    ReflectingSiteLaw μ B D i j W :=
  ⟨h.cut.enlarge hc,h.reflect⟩

theorem ReflectingSiteLaw.cluster {𝒜 : Set (Ideal (Point δ))} (h : LawCluster 𝒜 W)
    (ha : ∀ Z ∈ 𝒜, ReflectingSiteLaw μ B C i j Z) :
    ReflectingSiteLaw μ B C i j W := by
  refine ⟨h.cut fun Z hz => (ha Z hz).cut,?_⟩
  intro n γ hγ he
  by_contra hn
  have hs : W.Small (fun t => (t,n) ∈ B γ) := h.small _ fun Z hz =>
    ((ha Z hz).cut.ultra.small_iff_not_eventually _).mpr
      (fun ht => hn ((ha Z hz).reflect n γ hγ ht))
  exact (h.ultra.small_iff_not_eventually _).mp hs he

theorem TerminalPanel.reflecting_sites (h : TerminalPanel k μ B C i U V b)
    (hk : ∀ j, ℵ₀ ≤ k j)
    (hw : ∀ j, pseudopower (omegaStep (k j)) = Order.succ (omegaStep (k j)))
    (hB : JechSystem (rowArray k) B) :
    U.Eventually fun j => ReflectingSiteLaw μ B C i j (V j) := by
  apply U.eventually_mono h.anchored
  rintro j ⟨_,_,_,hp,hc,ha⟩
  refine ⟨h.law j,?_⟩
  rintro (_|n) γ hγ he
  · exact ha.terminal hk hw hB hp hc hγ he
  · exact ha n γ hγ he

end InfinitaryCombinatorics.PCF

/-!
# Choose one reflecting site law at every admissible depth
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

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
  {s₀ : ℕ → Point δ} {κ : Cardinal.{u}} {R₀ : Set (Point δ)}
/-- A site supporting arbitrarily deep laws already supports a single law
valid at each depth. A site with no such support uses a total fallback. -/
theorem choose_reflecting_site (hy : Antitone Y₀) (hU : CutLaw (Y₀ 0) i U)
    (μ : Cardinal.{u}) (B : Cardinal.{u} → Set (Point δ × ℕ)) (j : Point δ) :
    ∃ W, CutLaw (Y₀ 0) i W ∧ ∀ l, (∃ Z, ReflectingSiteLaw μ B (Y₀ l) i j Z) →
      ReflectingSiteLaw μ B (Y₀ l) i j W := by
  let J := {l : ℕ // ∃ Z, ReflectingSiteLaw μ B (Y₀ l) i j Z}
  by_cases he : Nonempty J
  · let G (l : J) := {W | ReflectingSiteLaw μ B (Y₀ l.val) i j W}
    have hg (l : J) : ∃ W ∈ G l, W.IsUltrafilterDual := by
      obtain ⟨W,hw⟩ := l.property
      exact ⟨W,hw,hw.cut.ultra⟩
    have hd (l r : J) : ∃ t : J, G t ⊆ G l ∧ G t ⊆ G r := by
      rcases le_total l.val r.val with h|h
      · exact ⟨r,fun _ hw => ReflectingSiteLaw.enlarge hw (hy h),Subset.rfl⟩
      · exact ⟨l,Subset.rfl,fun _ hw => ReflectingSiteLaw.enlarge hw (hy h)⟩
    obtain ⟨W,hW⟩ := law_cluster_of_directed (G := G) he hg hd
    have hw (l : J) : ReflectingSiteLaw μ B (Y₀ l.val) i j W :=
      ReflectingSiteLaw.cluster (hW l) fun _ h => h
    exact ⟨W,(hw he.some).cut.enlarge (hy (Nat.zero_le _)),fun l hl => hw ⟨l,hl⟩⟩
  exact ⟨U,hU,fun l hl => (he ⟨⟨l,hl⟩⟩).elim⟩

end InfinitaryCombinatorics.PCF

/-!
# A single anchor kernel for every incoming law at a cut
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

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
  {s₀ : ℕ → Point δ} {κ : Cardinal.{u}} {R₀ : Set (Point δ)}
/-- The kernel V is fixed before the input law and level. No intersection
of countably many conull sets is asserted. -/
structure UniversalAnchorKernel (μ : Cardinal.{u}) (B : Cardinal.{u} → Set (Point δ × ℕ))
    (Y₀ : ℕ → Set (Point δ)) (i : Point δ) (V : Point δ → Ideal (Point δ)) : Prop where
  base : ∀ j, CutLaw (Y₀ 0) i (V j)
  anchored : ∀ l U, CutLaw (Y₀ (l+1)) i U →
    U.Eventually fun j => ReflectingSiteLaw μ B (Y₀ l) i j (V j)

theorem PanelStack.universal_kernel (h : PanelStack k μ B R Y₀)
    (hk : ∀ j, ℵ₀ ≤ k j)
    (hw : ∀ j, pseudopower (omegaStep (k j)) = Order.succ (omegaStep (k j)))
    (hB : JechSystem (rowArray k) B) (hU : CutLaw (Y₀ 0) i U) :
    ∃ V, UniversalAnchorKernel μ B Y₀ i V := by
  choose V hV ha using choose_reflecting_site h.anti hU μ B
  refine ⟨V,hV,?_⟩
  intro l W hW
  obtain ⟨Z,b,hz⟩ := h.step l i W hW
  exact W.eventually_mono (hz.reflecting_sites hk hw hB)
    (fun j hj => ha j l ⟨Z j,hj⟩)

end InfinitaryCombinatorics.PCF

/-!
# Returns to every level and uniform tail control
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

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
  {s₀ : ℕ → Point δ} {κ : Cardinal.{u}} {R₀ : Set (Point δ)}
/-- The universal quantification over laws yields an actual tail of sites
at a fixed depth, not just a set large for a prescribed input. -/
theorem UniversalAnchorKernel.tail (h : UniversalAnchorKernel μ B Y₀ i V)
    (hi : ∃ t, t < i) (l : ℕ) :
    ∃ t < i, ∀ j ∈ Y₀ (l+1) ∩ Iio i, t < j → ReflectingSiteLaw μ B (Y₀ l) i j (V j) := by
  classical
  let X := {j ∈ Y₀ (l+1) ∩ Iio i | ¬ ReflectingSiteLaw μ B (Y₀ l) i j (V j)}
  by_contra hn
  have hp : (cutWindow X i hi).IsProper := by
    rintro ⟨t,ht,hs⟩
    exact hn ⟨t,ht,fun j hj h' => by
      by_contra he
      exact hs j ⟨hj,he⟩ h' trivial⟩
  obtain ⟨W,hw,hle⟩ := exists_ultrafilterDual_ideal_extending _ hp
  obtain ⟨hc,hX⟩ := cutWindow.law hw hle (C := Y₀ (l+1)) (fun _ hx => hx.1)
  exact hw.1.not_eventually_false (W.eventually_mono (W.eventually_and hX
    (h.anchored l W hc)) fun _ hj => hj.1.2 hj.2)

theorem UniversalAnchorKernel.join (h : UniversalAnchorKernel μ B Y₀ i V)
    (l : ℕ) (hu : CutLaw (Y₀ (l+1)) i U) : CutLaw (Y₀ l) i (U.fubini V) := by
  refine ⟨hu.ultra.fubini V (fun j => (h.base j).ultra),?_,?_⟩
  · exact (Ideal.fubini_eventually_iff U V _).mpr
      (U.eventually_mono (h.anchored l U hu) fun _ hj => hj.cut.sites)
  intro t ht
  exact (Ideal.fubini_eventually_iff U V _).mpr
    (U.eventually_of_forall fun j => (h.base j).finalSeg _ ht)

theorem UniversalAnchorKernel.reflect (h : UniversalAnchorKernel μ B Y₀ i V)
    (hu : CutLaw (Y₀ 1) i U) (hγ : γ < μ)
    (he : (U.fubini V).Eventually fun t => (t,n) ∈ B γ) :
    U.Eventually fun t => (t,n) ∈ B γ :=
  U.eventually_mono (U.eventually_and (h.anchored 0 U hu)
    ((Ideal.fubini_eventually_iff U V _).mp he)) fun _ hj => hj.1.reflect n γ hγ hj.2

end InfinitaryCombinatorics.PCF

/-!
# The terminal label is unchanged by the universal kernel
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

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
  {s₀ : ℕ → Point δ} {κ : Cardinal.{u}} {R₀ : Set (Point δ)}
theorem UniversalAnchorKernel.keep_defect (h : UniversalAnchorKernel μ B Y₀ i V)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j) (hB : JechSystem (rowArray k) B)
    (hr : Y₀ 0 ⊆ E) (htop : PrefixTop k E i τ)
    (hu : CutLaw (Y₀ 1) i U) (ht : TerminalDefect k μ U τ) :
    TerminalDefect k μ (U.fubini V) τ := by
  have hl := h.join 0 hu
  obtain ⟨ρ,_,hρ⟩ := ultra_tcf_indexed (a := horizontalRow k 0)
    (fun j => rowArray_regular hk (j,0)) hl.ultra
  have hle := htop.2 _ ((hl.enlarge hr).on_prefix hρ)
  have hge := terminal_le_of_mem hk hp hB hu.ultra ht.value
    (h.reflect hu (hle.trans_lt ht.below) (terminal_generator_large hk hp hB hl.ultra hρ))
  exact ⟨ht.below,ht.missing,le_antisymm hle hge ▸ hρ⟩

theorem UniversalAnchorKernel.rejections (h : UniversalAnchorKernel μ B Y₀ i V)
    (hu : CutLaw (Y₀ 1) i U) :
    RejectedBy (PureQuery μ B) U ⊆ RejectedBy (PureQuery μ B) (U.fubini V) := by
  have hw := (h.join 0 hu).ultra
  intro p hp'
  apply (hw.small_iff_not_eventually _).mpr
  intro he
  obtain ⟨hl,hj⟩ := (pure_query_iff hw).mp he
  exact (hu.ultra.small_iff_not_eventually _).mp hp'
    ((pure_query_iff hu.ultra).mpr ⟨hl,h.reflect hu hl hj⟩)

end InfinitaryCombinatorics.PCF

/-!
# Closure of saturated laws under kernel transitions
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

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
  {s₀ : ℕ → Point δ} {κ : Cardinal.{u}} {R₀ : Set (Point δ)}
theorem SaturatedPanelLaw.transition (h : SaturatedPanelLaw k μ B Y₀ i τ U)
    (hv : UniversalAnchorKernel μ B Y₀ i V)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j) (hB : JechSystem (rowArray k) B)
    (hr : Y₀ 0 ⊆ E) (htop : PrefixTop k E i τ) :
    SaturatedPanelLaw k μ B Y₀ i τ (U.fubini V) ∧
      RejectedBy (PureQuery μ B) (U.fubini V) = RejectedBy (PureQuery μ B) U := by
  have hc (l) := hv.join l (h.cut (l+1))
  have ht := hv.keep_defect hk hp hB hr htop (h.cut 1) h.defect
  have hle := hv.rejections (h.cut 1)
  have hge := h.extremal _ ⟨hc,ht⟩ hle
  exact ⟨⟨hc,ht,fun W hw hs => (h.extremal W hw (hle.trans hs)).trans hle⟩,
    Subset.antisymm hge hle⟩

theorem same_pure_hits (hu : U.IsUltrafilterDual) (hw : W.IsUltrafilterDual)
    (he : RejectedBy (PureQuery μ B) W = RejectedBy (PureQuery μ B) U)
    (hγ : γ < μ) (hh : U.Eventually fun j => (j,n+1) ∈ B γ) :
    W.Eventually fun j => (j,n+1) ∈ B γ := by
  by_contra hn
  have hq : (n,γ) ∈ RejectedBy (PureQuery μ B) W :=
    (hw.small_iff_not_eventually _).mpr (fun h' => hn ((pure_query_iff hw).mp h').2)
  rw [he] at hq
  exact (hu.small_iff_not_eventually _).mp hq ((pure_query_iff hu).mpr ⟨hγ,hh⟩)

end InfinitaryCombinatorics.PCF

/-!
# All capped fixed-row values and uncapped products for one kernel
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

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
  {s₀ : ℕ → Point δ} {κ : Cardinal.{u}} {R₀ : Set (Point δ)}
theorem capped_row_le_of_rejections
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j) (hB : JechSystem (rowArray k) B)
    (hu : U.IsUltrafilterDual) (hw : W.IsUltrafilterDual)
    (he : RejectedBy (PureQuery μ B) W = RejectedBy (PureQuery μ B) U)
    (ht : HasTrueCofinality (frame (pairedRow k (fun _ => n)) U) (length τ))
    (hv : HasTrueCofinality (frame (pairedRow k (fun _ => n)) W) (length ν)) :
    min μ ν ≤ min μ τ := by
  refine le_min (min_le_left _ _) ?_
  by_cases hl : τ < μ
  · exact (min_le_right _ _).trans (pairedRow_le_of_generator hk hp hB hw hv
      (same_pure_hits hu hw he hl (pairedRow_generator hk hp hB hu ht)))
  exact (min_le_left _ _).trans (le_of_not_gt hl)

theorem all_capped_rows_of_rejections
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j) (hB : JechSystem (rowArray k) B)
    (hu : U.IsUltrafilterDual) (hw : W.IsUltrafilterDual)
    (he : RejectedBy (PureQuery μ B) W = RejectedBy (PureQuery μ B) U) (n : ℕ) :
    SameCappedValue k μ n U W :=
  fun _ _ ht hv => le_antisymm
    (capped_row_le_of_rejections hk hp hB hw hu he.symm hv ht)
    (capped_row_le_of_rejections hk hp hB hu hw he ht hv)

theorem UniversalAnchorKernel.read_below (h : UniversalAnchorKernel μ B Y₀ i V)
    (hk : ∀ t, ℵ₀ ≤ k t) (hp : ∀ t, #(Point δ) < k t) (hu : U.IsUltrafilterDual)
    (hl : ν < μ) (he : SameCappedValue k μ n U (U.fubini V))
    (hv : HasTrueCofinality (frame (pairedRow k (fun _ => n)) U) (length ν)) :
    ReadsRowValue k n ν U V := by
  have hw (j) := (h.base j).ultra
  have ht := he.exact_below hk (hu.fubini V hw) hv hl
  refine ⟨ht,?_⟩
  intro a ha
  have hr (j) : (a j).IsRegular := by
    obtain ⟨ρ,hρ,hρ'⟩ := ultra_tcf_indexed (a := pairedRow k (fun _ => n))
      (fun t => rowArray_regular hk (t,n+1)) (hw j)
    exact unique_tcf _ hρ' (ha j) ▸ hρ
  obtain ⟨γ,_,hγ⟩ := ultra_tcf_indexed hr hu
  have hf := fubini_tcf (a := pairedRow k (fun _ => n))
    (fun j => rowArray_regular hk (j,n+1)) (fun j => (hp j).trans (lt_finStep_succ _ _))
    V hw ha hu hγ
  exact unique_tcf _ hf ht ▸ hγ

end InfinitaryCombinatorics.PCF

/-!
# Iterate a universal kernel without changing the fixed-row profile
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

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
  {s₀ : ℕ → Point δ} {κ : Cardinal.{u}} {R₀ : Set (Point δ)}
/-- A finite number of transitions, not an alleged equality of laws. -/
def panelOrbit (V : Point δ → Ideal (Point δ)) (U : Ideal (Point δ)) :
    ℕ → Ideal (Point δ) :=
  Nat.rec U (fun _ W => W.fubini V)

structure KernelOrbit (k : Point δ → Cardinal.{u}) (μ : Cardinal.{u})
    (B : Cardinal.{u} → Set (Point δ × ℕ)) (Y₀ : ℕ → Set (Point δ))
    (i : Point δ) (τ : Cardinal.{u}) (U : Ideal (Point δ))
    (V : Point δ → Ideal (Point δ)) : Prop where
  law : ∀ m, SaturatedPanelLaw k μ B Y₀ i τ (panelOrbit V U m)
  tests : ∀ m, RejectedBy (PureQuery μ B) (panelOrbit V U m) = RejectedBy (PureQuery μ B) U
  fixed : ∀ m n, SameCappedValue k μ n U (panelOrbit V U m)
  exact_read : ∀ m n ν, ν < μ →
    HasTrueCofinality (frame (pairedRow k (fun _ => n)) U) (length ν) →
    ReadsRowValue k n ν (panelOrbit V U m) V

theorem UniversalAnchorKernel.orbit (h : UniversalAnchorKernel μ B Y₀ i V)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j) (hB : JechSystem (rowArray k) B)
    (hr : Y₀ 0 ⊆ E) (htop : PrefixTop k E i τ)
    (hs : SaturatedPanelLaw k μ B Y₀ i τ U) :
    KernelOrbit k μ B Y₀ i τ U V := by
  have aux (m : ℕ) : SaturatedPanelLaw k μ B Y₀ i τ (panelOrbit V U m) ∧
      RejectedBy (PureQuery μ B) (panelOrbit V U m) = RejectedBy (PureQuery μ B) U := by
    induction m with
    | zero => exact ⟨hs,rfl⟩
    | succ m ih =>
      obtain ⟨hw,he⟩ := ih.1.transition h hk hp hB hr htop
      exact ⟨hw,he.trans ih.2⟩
  have hu (m) := ((aux m).1.cut 0).ultra
  have hf (m n) := all_capped_rows_of_rejections hk hp hB (hs.cut 0).ultra (hu m) (aux m).2 n
  refine ⟨fun m => (aux m).1,fun m => (aux m).2,hf,?_⟩
  intro m n ν hl ht
  have hstep : SameCappedValue k μ n (panelOrbit V U m) (panelOrbit V U m.succ) :=
    all_capped_rows_of_rejections hk hp hB (hu m) (hu m.succ)
      ((aux m.succ).2.trans (aux m).2.symm) n
  exact h.read_below hk hp (hu m) hl hstep ((hf m n).exact_below hk (hu m) ht hl)

end InfinitaryCombinatorics.PCF

/-!
# One kernel before the choice of any saturated law or row at a cut
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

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
  {s₀ : ℕ → Point δ} {κ : Cardinal.{u}} {R₀ : Set (Point δ)}
/-- One kernel handles every saturated incoming law and every finite
iterate at this cut, including all fixed rows simultaneously. -/
structure StationaryKernelWitness (k : Point δ → Cardinal.{u}) (μ : Cardinal.{u})
    (B : Cardinal.{u} → Set (Point δ × ℕ)) (Y₀ : ℕ → Set (Point δ))
    (i : Point δ) (V : Point δ → Ideal (Point δ)) : Prop where
  kernel : UniversalAnchorKernel μ B Y₀ i V
  witness : ∃ U τ, StablePanelLaw k μ B Y₀ i τ U
  universal : ∀ U τ, SaturatedPanelLaw k μ B Y₀ i τ U → KernelOrbit k μ B Y₀ i τ U V

theorem ReceiverData.stationary_kernel (h : ReceiverData k μ C D B P r f)
    (hf : FiniteRowClub k μ) (hm : μ.IsSingular) (hd : δ.IsRegular) (hu : ℵ₀ < δ)
    (hk : ∀ j, δ < k j) (hg : StrictMono k) (hc : ContinuousBelow k)
    (hw : ∀ j, pseudopower (omegaStep (k j)) = Order.succ (omegaStep (k j)))
    (hb : ∀ j, k j < μ) (he : ∀ ξ < μ, ∃ j, ξ < k j)
    (hbad : ¬ OmegaOneClub k μ) (hRE : R ⊆ E) (hED : E ⊆ D)
    (hR : IsClub R) (hdm : DominantTrace k μ B E R) :
    ∃ Y₀, PanelStack k μ B R Y₀ ∧ IsClub (⋂ l, Y₀ l) ∧
      PcfProject.Stationary {i ∈ (⋂ l, Y₀ l) | ∃ V, StationaryKernelWitness k μ B Y₀ i V} := by
  obtain ⟨Y₀,hy,hY,hs⟩ := h.stationary_stable_panels hf hm hd hu hk hg hc hw
    hb he hbad hRE hED hR hdm
  have h0 (j) := (hu.trans (hk j)).le
  have hp (j) := (mk_ord_toType δ).trans_lt (hk j)
  refine ⟨Y₀,hy,hY,stationary_mono ?_ hs⟩
  rintro i ⟨hi,U,τ,ht⟩
  obtain ⟨V,hV⟩ := hy.universal_kernel h0 hw h.system (ht.cut 0)
  refine ⟨hi,V,hV,⟨U,τ,ht⟩,?_⟩
  intro W γ hw'
  have htop := (hdm _ _ _ ((hw'.cut 0).enlarge (hy.sub 0)) hw'.defect).2.1
  exact hV.orbit h0 hp h.system ((hy.sub 0).trans hRE) htop hw'

end InfinitaryCombinatorics.PCF

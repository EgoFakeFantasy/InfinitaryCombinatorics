import InfinitaryCombinatorics.PCF.Sh805.DominantTerminalPanel

/-!
# Compactness for downward directed families of classes of site laws
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {I : Type u} {J : Type*} {𝒜 : Set (Ideal I)} {𝒰 : Ideal I}
  {Q : J → I → Prop} {G : J → Set (Ideal I)}

theorem LawCluster.enlarge (h : LawCluster 𝒜 𝒰)
    {𝒟 : Set (Ideal I)} (hd : 𝒜 ⊆ 𝒟) : LawCluster 𝒟 𝒰 :=
  ⟨h.ultra,fun A ha => h.small A (fun W hw => ha W (hd hw))⟩

theorem law_cluster_of_directed (hn : Nonempty J)
    (hu : ∀ j, ∃ W ∈ G j, W.IsUltrafilterDual)
    (hd : ∀ j r, ∃ t, G t ⊆ G j ∧ G t ⊆ G r) :
    ∃ W, ∀ j, LawCluster (G j) W := by
  let K : Ideal I := {
    Small := fun A => ∃ j, ∀ W ∈ G j, W.Small A
    empty_small := ⟨hn.some,fun W _ => W.empty_small⟩
    subset_small := by
      rintro _ _ ⟨j,hj⟩ hsub
      exact ⟨j,fun W hw => W.subset_small (hj W hw) hsub⟩
    union_small := by
      rintro _ _ ⟨j,hj⟩ ⟨r,hr⟩
      obtain ⟨t,ht,ht'⟩ := hd j r
      exact ⟨t,fun W hw => W.union_small (hj W (ht hw)) (hr W (ht' hw))⟩ }
  have hp : K.IsProper := by
    rintro ⟨j,hj⟩
    obtain ⟨W,hw,hW⟩ := hu j
    exact hW.1 (hj _ hw)
  obtain ⟨W,hW,hle⟩ := exists_ultrafilterDual_ideal_extending _ hp
  exact ⟨W,fun j => ⟨hW,fun A hA => hle A ⟨j,hA⟩⟩⟩

end InfinitaryCombinatorics.PCF

/-!
# A minimal simultaneous profile for any family of tests
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {I : Type u} {J : Type*} {𝒜 : Set (Ideal I)} {𝒰 : Ideal I}
  {Q : J → I → Prop} {G : J → Set (Ideal I)}
/-- Rejection of a test, expressed using the dual ideal. -/
def RejectedBy (Q : J → I → Prop) (𝒰 : Ideal I) : Set J :=
  {j | 𝒰.Small (Q j)}

/-- Choose one law, not a different maximizer for each coordinate.
No bound on the size of the set of tests is imposed. -/
theorem exists_maximal_rejection (Q : J → I → Prop) (hne : 𝒜.Nonempty)
    (hu : ∀ W ∈ 𝒜, W.IsUltrafilterDual)
    (hc : ∀ W, LawCluster 𝒜 W → W ∈ 𝒜) :
    ∃ W ∈ 𝒜, ∀ V ∈ 𝒜, RejectedBy Q W ⊆ RejectedBy Q V →
      RejectedBy Q V ⊆ RejectedBy Q W := by
  let P : Set (Set J) := {T | ∃ W ∈ 𝒜, T ⊆ RejectedBy Q W}
  have hchain : ∀ c : Set (Set J), c ⊆ P → IsChain (· ⊆ ·) c →
      c.Nonempty → ∃ T ∈ P, ∀ t ∈ c, t ⊆ T := by
    intro c hsub htot hne'
    let G (t : c) := {W ∈ 𝒜 | t.val ⊆ RejectedBy Q W}
    have hg (t : c) : ∃ W ∈ G t, W.IsUltrafilterDual := by
      obtain ⟨W,hw,hW⟩ := hsub t.property
      exact ⟨W,⟨hw,hW⟩,hu W hw⟩
    have hd (t r : c) : ∃ a, G a ⊆ G t ∧ G a ⊆ G r := by
      rcases htot.total t.property r.property with h|h
      · exact ⟨r,fun _ hx => ⟨hx.1,h.trans hx.2⟩,Subset.rfl⟩
      · exact ⟨t,Subset.rfl,fun _ hx => ⟨hx.1,h.trans hx.2⟩⟩
    obtain ⟨t,ht⟩ := hne'
    obtain ⟨W,hW⟩ := law_cluster_of_directed ⟨⟨t,ht⟩⟩ hg hd
    have hw : W ∈ 𝒜 := hc W ((hW ⟨t,ht⟩).enlarge fun _ h' => h'.1)
    refine ⟨RejectedBy Q W,⟨W,hw,Subset.rfl⟩,?_⟩
    intro a ha j hj
    exact (hW ⟨a,ha⟩).small _ (fun _ h' => h'.2 hj)
  obtain ⟨X,hX⟩ := hne
  obtain ⟨T,_,hT⟩ := zorn_subset_nonempty P hchain ∅ ⟨X,hX,empty_subset _⟩
  obtain ⟨W,hw,hW⟩ := hT.1
  exact ⟨W,hw,fun V hv hV =>
    (hT.2 (show RejectedBy Q V ∈ P from ⟨V,hv,Subset.rfl⟩) (hW.trans hV)).trans hW⟩

end InfinitaryCombinatorics.PCF

/-!
# Exact defect values and tail laws pass to cluster laws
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
theorem LawCluster.defect {𝒜 : Set (Ideal (Point δ))}
    (h : LawCluster 𝒜 U) (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hB : JechSystem (rowArray k) B)
    (ht : ∀ W ∈ 𝒜, W.IsUltrafilterDual ∧ TerminalDefect k μ W τ) :
    TerminalDefect k μ U τ := by
  have hn : 𝒜.Nonempty := by
    by_contra hx
    exact h.ultra.1 (h.small _ fun W hw => (hx ⟨W,hw⟩).elim)
  obtain ⟨W,hw⟩ := hn
  refine ⟨(ht W hw).2.below,(ht W hw).2.missing,?_⟩
  obtain ⟨ρ,_,hv⟩ := ultra_tcf_indexed (a := horizontalRow k 0)
    (fun t => rowArray_regular hk (t,0)) h.ultra
  have hle := terminal_le_of_mem hk hp hB h.ultra hv
    (h.retain fun V hV => terminal_generator_large hk hp hB (ht V hV).1 (ht V hV).2.value)
  have hge : τ ≤ ρ := by
    by_contra! hn
    refine (h.ultra.small_iff_not_eventually _).mp ?_ (terminal_generator_large hk hp hB h.ultra hv)
    apply h.small
    intro V hV
    exact ((ht V hV).1.small_iff_not_eventually _).mpr
      (fun he => hn.not_ge (terminal_le_of_mem hk hp hB (ht V hV).1 (ht V hV).2.value he))
  exact le_antisymm hle hge ▸ hv

end InfinitaryCombinatorics.PCF

/-!
# A panel cannot introduce low-generator hits for the pure rows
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
def PureQuery (μ : Cardinal.{u}) (B : Cardinal.{u} → Set (Point δ × ℕ))
    (p : ℕ × Cardinal.{u}) (t : Point δ) : Prop :=
  p.2 < μ ∧ (t,p.1+1) ∈ B p.2

theorem pure_query_iff {p : ℕ × Cardinal.{u}} (hu : U.IsUltrafilterDual) :
    U.Eventually (PureQuery μ B p) ↔
      p.2 < μ ∧ U.Eventually fun t => (t,p.1+1) ∈ B p.2 := by
  constructor
  · intro h
    refine ⟨?_,U.eventually_mono h fun _ ht => ht.2⟩
    by_contra hn
    exact hu.1.not_eventually_of_forall_not (P := PureQuery μ B p) (fun _ ht => hn ht.1) h
  · rintro ⟨hl,he⟩
    exact U.eventually_mono he fun _ ht => ⟨hl,ht⟩

theorem TerminalPanel.pure_reflect (h : TerminalPanel k μ B R i U V b)
    {p : ℕ × Cardinal.{u}} (he : (U.fubini V).Eventually (PureQuery μ B p)) :
    U.Eventually (PureQuery μ B p) := by
  have hx := (Ideal.fubini_eventually_iff U V _).mp he
  apply U.eventually_mono (U.eventually_and h.anchored hx)
  rintro j ⟨⟨_,_,_,_,hV,ha⟩,hj⟩
  obtain ⟨hl,hh⟩ := (pure_query_iff hV.ultra).mp hj
  exact ⟨hl,ha _ _ hl hh⟩

theorem TerminalPanel.test_inclusion (h : TerminalPanel k μ B R i U V b)
    (hu : U.IsUltrafilterDual) :
    RejectedBy (PureQuery μ B) U ⊆ RejectedBy (PureQuery μ B) (U.fubini V) := by
  intro p hp'
  exact ((h.join hu).ultra.small_iff_not_eventually _).mpr
    (fun he => (hu.small_iff_not_eventually _).mp hp' (h.pure_reflect he))

end InfinitaryCombinatorics.PCF

/-!
# One fixed extremal defect law for a countable stack of traces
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
def RowLimitLaws (k : Point δ → Cardinal.{u}) (μ : Cardinal.{u})
    (Y₀ : ℕ → Set (Point δ)) (i : Point δ) (τ : Cardinal.{u}) :
    Set (Ideal (Point δ)) :=
  {U | (∀ l, CutLaw (Y₀ l) i U) ∧ TerminalDefect k μ U τ}

/-- A law on each trace level, not necessarily on their intersection. -/
structure SaturatedPanelLaw (k : Point δ → Cardinal.{u}) (μ : Cardinal.{u})
    (B : Cardinal.{u} → Set (Point δ × ℕ)) (Y₀ : ℕ → Set (Point δ)) (i : Point δ)
    (τ : Cardinal.{u}) (U : Ideal (Point δ)) : Prop where
  cut : ∀ l, CutLaw (Y₀ l) i U
  defect : TerminalDefect k μ U τ
  extremal : ∀ W ∈ RowLimitLaws k μ Y₀ i τ,
    RejectedBy (PureQuery μ B) U ⊆ RejectedBy (PureQuery μ B) W →
      RejectedBy (PureQuery μ B) W ⊆ RejectedBy (PureQuery μ B) U

theorem exists_saturated_panel_law (hk : ∀ j, ℵ₀ ≤ k j)
    (hp : ∀ j, #(Point δ) < k j) (hB : JechSystem (rowArray k) B)
    (hne : (RowLimitLaws k μ Y₀ i τ).Nonempty) :
    ∃ U, SaturatedPanelLaw k μ B Y₀ i τ U := by
  have hu : ∀ W ∈ RowLimitLaws k μ Y₀ i τ, W.IsUltrafilterDual :=
    fun _ hW => (hW.1 0).ultra
  have hc : ∀ W, LawCluster (RowLimitLaws k μ Y₀ i τ) W → W ∈ RowLimitLaws k μ Y₀ i τ := by
    intro W hw
    exact ⟨fun l => hw.cut (fun _ hz => hz.1 l),
      hw.defect hk hp hB (fun _ hz => ⟨(hz.1 0).ultra,hz.2⟩)⟩
  obtain ⟨W,hw,hW⟩ := exists_maximal_rejection (PureQuery μ B) hne hu hc
  exact ⟨W,hw.1,hw.2,hW⟩

end InfinitaryCombinatorics.PCF

/-!
# Pointwise eventual recovery for all competing anchor systems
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
/-- Occurrence at the chosen law becomes unavoidable at all sufficiently
deep levels. The level can depend on the test, never on the competing law. -/
theorem SaturatedPanelLaw.recovery (h : SaturatedPanelLaw k μ B Y₀ i τ U)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j) (hB : JechSystem (rowArray k) B)
    (hy : Antitone Y₀) {p : ℕ × Cardinal.{u}} (he : U.Eventually (PureQuery μ B p)) :
    ∃ d, ∀ l ≥ d, ∀ W, CutLaw (Y₀ l) i W → TerminalDefect k μ W τ →
      RejectedBy (PureQuery μ B) U ⊆ RejectedBy (PureQuery μ B) W →
      W.Eventually (PureQuery μ B p) := by
  classical
  by_contra hn
  push Not at hn
  let G (l : ℕ) : Set (Ideal (Point δ)) :=
    {W | CutLaw (Y₀ l) i W ∧ TerminalDefect k μ W τ ∧
      RejectedBy (PureQuery μ B) U ⊆ RejectedBy (PureQuery μ B) W ∧
      W.Small (PureQuery μ B p)}
  have hg (d) : ∃ W ∈ G d, W.IsUltrafilterDual := by
    obtain ⟨l,hl,W,hw,ht,hs,hn'⟩ := hn d
    exact ⟨W,⟨hw.enlarge (hy hl),ht,hs,(hw.ultra.small_iff_not_eventually _).mpr hn'⟩,hw.ultra⟩
  have ha : Antitone G := by
    intro l m hl W hw
    exact ⟨hw.1.enlarge (hy hl),hw.2⟩
  obtain ⟨W,hW⟩ := law_cluster_of_directed (G := G) ⟨0⟩ hg
    (fun l m => ⟨max l m,ha (le_max_left _ _),ha (le_max_right _ _)⟩)
  have hw : W ∈ RowLimitLaws k μ Y₀ i τ :=
    ⟨fun l => (hW l).cut (fun _ h' => h'.1),
      (hW 0).defect hk hp hB (fun _ h' => ⟨h'.1.ultra,h'.2.1⟩)⟩
  have hs : RejectedBy (PureQuery μ B) U ⊆ RejectedBy (PureQuery μ B) W :=
    fun _ h' => (hW 0).small _ (fun _ hv => hv.2.2.1 h')
  have hp' : p ∈ RejectedBy (PureQuery μ B) W := (hW 0).small _ (fun _ hv => hv.2.2.2)
  exact ((h.cut 0).ultra.small_iff_not_eventually _).mp (h.extremal W hw hs hp') he

end InfinitaryCombinatorics.PCF

/-!
# Read each fixed low pure row at the same law across all deep panels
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
/-- Output and input are identical below μ; values above the cutoff
are not identified. The whole assertion is uniform over the competing
panels at a given level. -/
def SameCappedValue (k : Point δ → Cardinal.{u}) (μ : Cardinal.{u}) (n : ℕ)
    (U W : Ideal (Point δ)) : Prop :=
  ∀ ρ γ, HasTrueCofinality (frame (pairedRow k (fun _ => n)) U) (length ρ) →
    HasTrueCofinality (frame (pairedRow k (fun _ => n)) W) (length γ) →
    min μ ρ = min μ γ

theorem TerminalPanel.pure_lower_cap (h : TerminalPanel k μ B R i U V b)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j) (hB : JechSystem (rowArray k) B)
    (hu : U.IsUltrafilterDual)
    (hv : HasTrueCofinality (frame (pairedRow k (fun _ => n)) U) (length ν))
    (hw : HasTrueCofinality (frame (pairedRow k (fun _ => n)) (U.fubini V)) (length γ)) :
    min μ ν ≤ min μ γ := by
  refine le_min (min_le_left _ _) ?_
  by_cases hl : γ < μ
  · have he : (U.fubini V).Eventually (PureQuery μ B (n,γ)) :=
      (pure_query_iff (h.join hu).ultra).mpr
        ⟨hl,pairedRow_generator hk hp hB (h.join hu).ultra hw⟩
    exact (min_le_right _ _).trans (pairedRow_le_of_generator hk hp hB hu hv
      ((pure_query_iff hu).mp (h.pure_reflect he)).2)
  exact (min_le_left _ _).trans (le_of_not_gt hl)

theorem SaturatedPanelLaw.row_recovery (h : SaturatedPanelLaw k μ B Y₀ i τ U)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j) (hB : JechSystem (rowArray k) B)
    (hy : Antitone Y₀) (n : ℕ) :
    ∃ d, ∀ l ≥ d, ∀ V b, ExactPanel k μ B (Y₀ l) i U τ V b →
      SameCappedValue k μ n U (U.fubini V) := by
  have hu := (h.cut 0).ultra
  obtain ⟨ρ,_,hr⟩ := ultra_tcf_indexed (a := pairedRow k (fun _ => n))
    (fun x => rowArray_regular hk (x,n+1)) hu
  by_cases hρ : ρ < μ
  · have he : U.Eventually (PureQuery μ B (n,ρ)) :=
      (pure_query_iff hu).mpr ⟨hρ,pairedRow_generator hk hp hB hu hr⟩
    obtain ⟨d,hd⟩ := h.recovery hk hp hB hy he
    refine ⟨d,?_⟩
    intro l hl V b hx ρ' γ hr' hγ
    have hj := hx.join hu
    have hv := hd l hl _ hj ⟨h.defect.below,h.defect.missing,hx.joint_value⟩
      (hx.test_inclusion hu)
    have hle := pairedRow_le_of_generator hk hp hB hj.ultra hγ
      ((pure_query_iff hj.ultra).mp hv).2
    exact le_antisymm (hx.pure_lower_cap hk hp hB hu hr' hγ)
      (min_le_min_left μ (hle.trans_eq (unique_tcf _ hr hr')))
  refine ⟨0,?_⟩
  intro l _ V b hx ρ' γ hr' hγ
  have hle : μ ≤ ρ' := (le_of_not_gt hρ).trans_eq (unique_tcf _ hr hr')
  exact le_antisymm (hx.pure_lower_cap hk hp hB hu hr' hγ)
    (le_min (min_le_left _ _) ((min_le_left _ _).trans hle))

end InfinitaryCombinatorics.PCF

/-!
# A countable descending stack of genuine panels with one fixed outer law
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
structure PanelStack (k : Point δ → Cardinal.{u}) (μ : Cardinal.{u})
    (B : Cardinal.{u} → Set (Point δ × ℕ)) (R : Set (Point δ))
    (Y₀ : ℕ → Set (Point δ)) : Prop where
  anti : Antitone Y₀
  sub : ∀ l, Y₀ l ⊆ R
  step : ∀ l i U, CutLaw (Y₀ (l+1)) i U → ∃ V b, TerminalPanel k μ B (Y₀ l) i U V b

structure StablePanelLaw (k : Point δ → Cardinal.{u}) (μ : Cardinal.{u})
    (B : Cardinal.{u} → Set (Point δ × ℕ)) (Y₀ : ℕ → Set (Point δ)) (i : Point δ)
    (τ : Cardinal.{u}) (U : Ideal (Point δ)) : Prop extends
    SaturatedPanelLaw k μ B Y₀ i τ U where
  panels : ∀ l, ∃ V b, ExactPanel k μ B (Y₀ l) i U τ V b
  fixed : ∀ n, ∃ d, ∀ l ≥ d, ∀ V b, ExactPanel k μ B (Y₀ l) i U τ V b →
    SameCappedValue k μ n U (U.fubini V)

theorem PanelStack.stable (h : PanelStack k μ B R Y₀)
    (hu : ℵ₀ < δ) (hk : ∀ j, δ < k j) (hg : StrictMono k) (hc : ContinuousBelow k)
    (hw : ∀ j, pseudopower (omegaStep (k j)) = Order.succ (omegaStep (k j)))
    (hB : JechSystem (rowArray k) B) (hr : R ⊆ E) (hdm : DominantTrace k μ B E R)
    (hU : CutLaw (⋂ l, Y₀ l) i U) (ht : TerminalDefect k μ U τ) :
    ∃ W, StablePanelLaw k μ B Y₀ i τ W := by
  have h0 (j) := (hu.trans (hk j)).le
  have hp (j) := (mk_ord_toType δ).trans_lt (hk j)
  obtain ⟨W,hW⟩ := exists_saturated_panel_law h0 hp hB (Y₀ := Y₀)
    ⟨U,fun l => hU.enlarge (iInter_subset _ l),ht⟩
  refine ⟨W,hW,?_,hW.row_recovery h0 hp hB h.anti⟩
  intro l
  obtain ⟨V,b,hp'⟩ := h.step l i W (hW.cut (l+1))
  have hl : DominantTrace k μ B E (Y₀ l) :=
    fun _ _ _ hj hj' => hdm _ _ _ (hj.enlarge (h.sub l)) hj'
  exact ⟨V,b,hp'.exact_panel hu hk hc hg hw hB (hW.cut (l+1)) hW.defect
    (h.anti (Nat.le_succ l)) ((h.sub l).trans hr) hl⟩

theorem ReceiverData.panel_stack (h : ReceiverData k μ C D B P r f)
    (hd : δ.IsRegular) (hu : ℵ₀ < δ)
    (hk : ∀ j, δ < k j) (hg : StrictMono k) (hc : ContinuousBelow k)
    (hw : ∀ j, pseudopower (omegaStep (k j)) = Order.succ (omegaStep (k j)))
    (hR : IsClub R) (hsub : R ⊆ D) :
    ∃ Y₀, PanelStack k μ B R Y₀ ∧ IsClub (⋂ l, Y₀ l) := by
  classical
  letI := Cardinal.noMaxOrder hd.aleph0_le
  letI := point_nonempty hd
  have hco : Order.cof (Point δ) = δ := (Ordinal.cof_toType _).trans hd.cof_ord
  have hcf := hco.trans_ne hu.ne'
  have hω : Cardinal.lift.{u,0} (#ℕ) < Cardinal.lift.{0,u} (Order.cof (Point δ)) := by
    simpa only [mk_nat,lift_aleph0,hco] using
      (Cardinal.lift_lt.mpr hu : Cardinal.lift.{0,u} ℵ₀ < Cardinal.lift.{0,u} δ)
  let Z := {Y : Set (Point δ) // IsClub Y ∧ Y ⊆ R}
  have aux (s : Z) : ∃ t : Z, t.val ⊆ s.val ∧ TerraceReflection k μ B s.val t.val := by
    obtain ⟨Y,hy,hY,ha⟩ := h.reflect_subclub hd hu hk hg hc hw s.property.1
      (s.property.2.trans hsub)
    exact ⟨⟨Y,hY,hy.trans s.property.2⟩,hy,ha⟩
  choose a ha ha' using aux
  let z : ℕ → Z := Nat.rec ⟨R,hR,Subset.rfl⟩ (fun _ => a)
  refine ⟨fun l => (z l).val,⟨antitone_nat_of_succ_le (fun l => ha (z l)),
    fun l => (z l).property.2,?_⟩,IsClub.iInter hcf hω (fun l => (z l).property.1)⟩
  intro l i U hU
  have hi := strictLimitPoints_subset_of_dirSupClosed
    (z (l+1)).property.1.dirSupClosed hU.strict_limit
  exact (ha' (z l)).panel (fun j => (hu.trans (hk j)).le) hi (ha (z l)) hU

end InfinitaryCombinatorics.PCF

/-!
# Stationarily many actual pure-row saturation witnesses in the dominant case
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
/-- Saturation is simultaneous over fixed tests. It is not a joint
stage for all heights. The chosen law belongs to every level, which
need not mean that it concentrates on their countable intersection. -/
theorem ReceiverData.stationary_stable_panels (h : ReceiverData k μ C D B P r f)
    (hf : FiniteRowClub k μ) (hm : μ.IsSingular) (hd : δ.IsRegular) (hu : ℵ₀ < δ)
    (hk : ∀ j, δ < k j) (hg : StrictMono k) (hc : ContinuousBelow k)
    (hw : ∀ j, pseudopower (omegaStep (k j)) = Order.succ (omegaStep (k j)))
    (hb : ∀ j, k j < μ) (he : ∀ ξ < μ, ∃ j, ξ < k j)
    (hbad : ¬ OmegaOneClub k μ) (hRE : R ⊆ E) (hED : E ⊆ D)
    (hR : IsClub R) (hdm : DominantTrace k μ B E R) :
    ∃ Y₀, PanelStack k μ B R Y₀ ∧ IsClub (⋂ l, Y₀ l) ∧
      PcfProject.Stationary {i ∈ (⋂ l, Y₀ l) | ∃ U τ, StablePanelLaw k μ B Y₀ i τ U} := by
  obtain ⟨Y₀,hy,hY⟩ := h.panel_stack hd hu hk hg hc hw hR (hRE.trans hED)
  obtain ⟨Q,hQ,_,_,hst⟩ := hf.stationary_terminal_cuts hm hd hu hk hb hg hc he hw hbad hY
  refine ⟨Y₀,hy,hY,stationary_mono ?_ hst⟩
  rintro i ⟨hi,_,X,hX,_,_,τ,hlo,hn,_,_,U,hU,hτ,_⟩
  have hcut := hU.enlarge (hX.trans hQ)
  have hdef : TerminalDefect k μ U τ := ⟨hlo,hn,hτ⟩
  obtain ⟨W,hW⟩ := hy.stable hu hk hg hc hw h.system hRE hdm hcut hdef
  exact ⟨strictLimitPoints_subset_of_dirSupClosed hY.dirSupClosed
    (strictLimitPoints_mono hQ hi),W,τ,hW⟩

end InfinitaryCombinatorics.PCF

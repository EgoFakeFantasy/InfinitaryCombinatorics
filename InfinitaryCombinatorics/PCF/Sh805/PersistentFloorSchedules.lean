import InfinitaryCombinatorics.PCF.Sh805.StationaryPanelKernel

/-!
# All-depth anchor laws at one emitting site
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
  {J : Point δ → ℕ → Point δ → Ideal (Point δ)}
  {M : Point δ → ℕ} {Z₀ : Point δ → Ideal (Point δ)}
/-- We restrict the *query* to labels below μ, not the product. The
index n=0 denotes the terminal row. -/
def SiteQuery (μ : Cardinal.{u}) (B : Cardinal.{u} → Set (Point δ × ℕ))
    (p : ℕ × {γ : Cardinal.{u} // γ < μ}) (t : Point δ) : Prop :=
  (t,p.1) ∈ B p.2.val

def AnchorLawSpace (μ : Cardinal.{u}) (B : Cardinal.{u} → Set (Point δ × ℕ))
    (Y₀ : ℕ → Set (Point δ)) (i j : Point δ) : Set (Ideal (Point δ)) :=
  {W | ∀ l, ReflectingSiteLaw μ B (Y₀ l) i j W}

theorem anchor_law_space_closed (h : LawCluster (AnchorLawSpace μ B Y₀ i j) W) :
    W ∈ AnchorLawSpace μ B Y₀ i j :=
  fun l => ReflectingSiteLaw.cluster h fun _ hw => hw l

theorem TerminalPanel.anchor_law_spaces (h : TerminalPanel k μ B (⋂ l, Y₀ l) i U V b)
    (hk : ∀ j, ℵ₀ ≤ k j)
    (hw : ∀ j, pseudopower (omegaStep (k j)) = Order.succ (omegaStep (k j)))
    (hB : JechSystem (rowArray k) B) :
    U.Eventually fun j => (AnchorLawSpace μ B Y₀ i j).Nonempty :=
  U.eventually_mono (h.reflecting_sites hk hw hB) fun j hj =>
    ⟨V j,fun l => hj.enlarge (iInter_subset _ l)⟩

end InfinitaryCombinatorics.PCF

/-!
# Saturate independently at each anchor, with no prescribed defect label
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
  {J : Point δ → ℕ → Point δ → Ideal (Point δ)}
  {M : Point δ → ℕ} {Z₀ : Point δ → Ideal (Point δ)}
structure SaturatedSiteLaw (μ : Cardinal.{u}) (B : Cardinal.{u} → Set (Point δ × ℕ))
    (Y₀ : ℕ → Set (Point δ)) (i j : Point δ) (W : Ideal (Point δ)) : Prop where
  legal : W ∈ AnchorLawSpace μ B Y₀ i j
  maximal : ∀ Z ∈ AnchorLawSpace μ B Y₀ i j,
    RejectedBy (SiteQuery μ B) W ⊆ RejectedBy (SiteQuery μ B) Z →
      RejectedBy (SiteQuery μ B) Z ⊆ RejectedBy (SiteQuery μ B) W

theorem exists_saturated_site_law (h : (AnchorLawSpace μ B Y₀ i j).Nonempty) :
    ∃ W, SaturatedSiteLaw μ B Y₀ i j W := by
  obtain ⟨W,hw,hm⟩ := exists_maximal_rejection (SiteQuery μ B) h
    (fun _ hz => (hz 0).cut.ultra) (fun _ hz => anchor_law_space_closed hz)
  exact ⟨W,hw,hm⟩

theorem SaturatedSiteLaw.hits (h : SaturatedSiteLaw μ B Y₀ i j W)
    (hu : U ∈ AnchorLawSpace μ B Y₀ i j)
    (he : RejectedBy (SiteQuery μ B) U = RejectedBy (SiteQuery μ B) W)
    (n : ℕ) (hγ : γ < μ) :
    (U.Eventually fun t => (t,n) ∈ B γ) ↔ (W.Eventually fun t => (t,n) ∈ B γ) := by
  let p : ℕ × {ν : Cardinal.{u} // ν < μ} := (n,⟨γ,hγ⟩)
  have hs : U.Small (SiteQuery μ B p) ↔ W.Small (SiteQuery μ B p) :=
    Set.ext_iff.mp he p
  rw [(hu 0).cut.ultra.small_iff_not_eventually,
    (h.legal 0).cut.ultra.small_iff_not_eventually] at hs
  exact not_iff_not.mp hs

end InfinitaryCombinatorics.PCF

/-!
# A return under any universal kernel preserves the emitting site's maximal profile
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
  {J : Point δ → ℕ → Point δ → Ideal (Point δ)}
  {M : Point δ → ℕ} {Z₀ : Point δ → Ideal (Point δ)}
theorem SaturatedSiteLaw.step (h : SaturatedSiteLaw μ B Y₀ i j W)
    (hv : UniversalAnchorKernel μ B Y₀ i V) :
    SaturatedSiteLaw μ B Y₀ i j (W.fubini V) ∧
      RejectedBy (SiteQuery μ B) (W.fubini V) = RejectedBy (SiteQuery μ B) W := by
  have hu := (h.legal 1).cut
  have ha : W.fubini V ∈ AnchorLawSpace μ B Y₀ i j :=
    fun l => ⟨hv.join l (h.legal (l+1)).cut,fun n γ hγ he =>
      (h.legal l).reflect n γ hγ (hv.reflect hu hγ he)⟩
  have hs : RejectedBy (SiteQuery μ B) W ⊆ RejectedBy (SiteQuery μ B) (W.fubini V) := by
    intro p hp'
    exact ((ha 0).cut.ultra.small_iff_not_eventually _).mpr fun he =>
      (hu.ultra.small_iff_not_eventually _).mp hp' (hv.reflect hu p.2.property (n := p.1) he)
  have hr := h.maximal _ ha hs
  exact ⟨⟨ha,fun L hl hL => (h.maximal L hl (hs.trans hL)).trans hs⟩,
    Subset.antisymm hr hs⟩

end InfinitaryCombinatorics.PCF

/-!
# Different kernels may be chosen at successive steps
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
  {J : Point δ → ℕ → Point δ → Ideal (Point δ)}
  {M : Point δ → ℕ} {Z₀ : Point δ → Ideal (Point δ)}
def anchorWalk (H : ℕ → Point δ → Ideal (Point δ)) (W : Ideal (Point δ)) :
    ℕ → Ideal (Point δ) := Nat.rec W (fun m Z => Z.fubini (H m))

theorem anchorWalk.cut (h : ∀ l, CutLaw (Y₀ l) i W)
    (hh : ∀ m, UniversalAnchorKernel μ B Y₀ i (H m)) (m l : ℕ) :
    CutLaw (Y₀ l) i (anchorWalk H W m) := by
  induction m generalizing l with
  | zero => exact h l
  | succ m ih => exact (hh m).join l (ih (l+1))

theorem SaturatedSiteLaw.walk (h : SaturatedSiteLaw μ B Y₀ i j W)
    (hh : ∀ m, UniversalAnchorKernel μ B Y₀ i (H m)) (m : ℕ) :
    SaturatedSiteLaw μ B Y₀ i j (anchorWalk H W m) ∧
      RejectedBy (SiteQuery μ B) (anchorWalk H W m) = RejectedBy (SiteQuery μ B) W := by
  induction m with
  | zero => exact ⟨h,rfl⟩
  | succ m ih =>
    obtain ⟨hs,he⟩ := ih.1.step (hh m)
    exact ⟨hs,he.trans ih.2⟩

theorem SaturatedSiteLaw.walk_hits (h : SaturatedSiteLaw μ B Y₀ i j W)
    (hh : ∀ m, UniversalAnchorKernel μ B Y₀ i (H m)) (m n : ℕ) (hγ : γ < μ) :
    ((anchorWalk H W m).Eventually fun t => (t,n) ∈ B γ) ↔
       (W.Eventually fun t => (t,n) ∈ B γ) :=
  h.hits (h.walk hh m).1.legal (h.walk hh m).2 n hγ

end InfinitaryCombinatorics.PCF

/-!
# Site-dependent walk lengths and site-dependent kernels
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
  {J : Point δ → ℕ → Point δ → Ideal (Point δ)}
  {M : Point δ → ℕ} {Z₀ : Point δ → Ideal (Point δ)}
/-- Both the duration and the sequence of kernels can vary with the
emitting site. There is no common finite upper bound on durations. -/
def scheduledReturn (V : Point δ → Ideal (Point δ))
    (J : Point δ → ℕ → Point δ → Ideal (Point δ)) (M : Point δ → ℕ)
    (j : Point δ) : Ideal (Point δ) :=
  anchorWalk (J j) (V j) (M j)

structure SaturatedEmission (μ : Cardinal.{u}) (B : Cardinal.{u} → Set (Point δ × ℕ))
    (Y₀ : ℕ → Set (Point δ)) (i : Point δ) (U : Ideal (Point δ))
    (V : Point δ → Ideal (Point δ)) : Prop where
  law : ∀ j l, CutLaw (Y₀ l) i (V j)
  emit : U.Eventually fun j => SaturatedSiteLaw μ B Y₀ i j (V j)

theorem SaturatedEmission.schedule (h : SaturatedEmission μ B Y₀ i U V)
    (hh : ∀ j m, UniversalAnchorKernel μ B Y₀ i (J j m)) (M : Point δ → ℕ) :
    SaturatedEmission μ B Y₀ i U (scheduledReturn V J M) :=
  ⟨fun j l => anchorWalk.cut (h.law j) (hh j) (M j) l,
    U.eventually_mono h.emit fun j hj => (hj.walk (hh j) (M j)).1⟩

theorem SaturatedEmission.join (h : SaturatedEmission μ B Y₀ i U V)
    (hu : U.IsUltrafilterDual) (l : ℕ) :
    CutLaw (Y₀ l) i (U.fubini V) :=
  ⟨hu.fubini V (fun j => (h.law j l).ultra),
    (Ideal.fubini_eventually_iff U V _).mpr (U.eventually_of_forall fun j => (h.law j l).sites),
    fun t ht => (Ideal.fubini_eventually_iff U V _).mpr
      (U.eventually_of_forall fun j => (h.law j l).finalSeg t ht)⟩

end InfinitaryCombinatorics.PCF

/-!
# Build the emission after a separate reflection into the common club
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
  {J : Point δ → ℕ → Point δ → Ideal (Point δ)}
  {M : Point δ → ℕ} {Z₀ : Point δ → Ideal (Point δ)}
/-- Use one panel on the actual intersection before taking any law limits.
No countable intersection of ultrafilter-large sets is used. -/
theorem TerminalPanel.saturated_emission (h : TerminalPanel k μ B (⋂ l, Y₀ l) i U V b)
    (hk : ∀ j, ℵ₀ ≤ k j)
    (hw : ∀ j, pseudopower (omegaStep (k j)) = Order.succ (omegaStep (k j)))
    (hB : JechSystem (rowArray k) B) :
    ∃ Z, SaturatedEmission μ B Y₀ i U Z := by
  have aux (j) : ∃ W, (∀ l, CutLaw (Y₀ l) i W) ∧ ((AnchorLawSpace μ B Y₀ i j).Nonempty →
      SaturatedSiteLaw μ B Y₀ i j W) := by
    by_cases he : (AnchorLawSpace μ B Y₀ i j).Nonempty
    · obtain ⟨W,hw'⟩ := exists_saturated_site_law he
      exact ⟨W,fun l => (hw'.legal l).cut,fun _ => hw'⟩
    exact ⟨V j,fun l => (h.law j).enlarge (iInter_subset _ l),fun hn => (he hn).elim⟩
  choose Z hZ hz using aux
  exact ⟨Z,hZ,U.eventually_mono (h.anchor_law_spaces hk hw hB) hz⟩

theorem SaturatedEmission.reflect (h : SaturatedEmission μ B Y₀ i U V)
    (hγ : γ < μ) (he : (U.fubini V).Eventually fun t => (t,n) ∈ B γ) :
    U.Eventually fun t => (t,n) ∈ B γ :=
  U.eventually_mono (U.eventually_and h.emit ((Ideal.fubini_eventually_iff U V _).mp he))
    fun _ hj => (hj.1.legal 0).reflect n γ hγ hj.2

end InfinitaryCombinatorics.PCF

/-!
# All allowed emissions preserve the true original terminal defect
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
  {J : Point δ → ℕ → Point δ → Ideal (Point δ)}
  {M : Point δ → ℕ} {Z₀ : Point δ → Ideal (Point δ)}
theorem SaturatedEmission.defect (h : SaturatedEmission μ B Y₀ i U V)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j) (hB : JechSystem (rowArray k) B)
    (hr : Y₀ 0 ⊆ E) (htop : PrefixTop k E i τ)
    (hu : U.IsUltrafilterDual) (ht : TerminalDefect k μ U τ) :
    TerminalDefect k μ (U.fubini V) τ := by
  have hl := h.join hu 0
  obtain ⟨ρ,_,hρ⟩ := ultra_tcf_indexed (a := horizontalRow k 0)
    (fun j => rowArray_regular hk (j,0)) hl.ultra
  have hle := htop.2 _ ((hl.enlarge hr).on_prefix hρ)
  have hge := terminal_le_of_mem hk hp hB hu ht.value
    (h.reflect (hle.trans_lt ht.below) (terminal_generator_large hk hp hB hl.ultra hρ))
  exact ⟨ht.below,ht.missing,le_antisymm hle hge ▸ hρ⟩

theorem SaturatedEmission.same_site_hits (h : SaturatedEmission μ B Y₀ i U V)
    (hh : ∀ j m, UniversalAnchorKernel μ B Y₀ i (J j m)) (M : Point δ → ℕ) :
    U.Eventually fun j => ∀ n : ℕ, ∀ γ < μ,
      ((scheduledReturn V J M j).Eventually fun t => (t,n) ∈ B γ) ↔
        ((V j).Eventually fun t => (t,n) ∈ B γ) :=
  U.eventually_mono h.emit fun j hj n _ hγ => hj.walk_hits (hh j) (M j) n hγ

end InfinitaryCombinatorics.PCF

/-!
# Recover the true inner value at a row indexed by the emitting site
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
  {J : Point δ → ℕ → Point δ → Ideal (Point δ)}
  {M : Point δ → ℕ} {Z₀ : Point δ → Ideal (Point δ)}
/-- On one set of emitting sites (chosen before the schedule or row),
the low value of any requested row survives. -/
theorem SaturatedEmission.site_readings (h : SaturatedEmission μ B Y₀ i U V)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j) (hB : JechSystem (rowArray k) B) :
    U.Eventually fun j =>
      ∀ H : ℕ → Point δ → Ideal (Point δ), (∀ m, UniversalAnchorKernel μ B Y₀ i (H m)) →
        ∀ m n ν, ν < μ →
          HasTrueCofinality (frame (pairedRow k (fun _ => n)) (V j)) (length ν) →
          HasTrueCofinality (frame (pairedRow k (fun _ => n)) (anchorWalk H (V j) m))
            (length ν) := by
  apply U.eventually_mono h.emit
  intro j hj H hh m n ν hl ht
  have hu := (hj.legal 0).cut.ultra
  have hw := ((hj.walk hh m).1.legal 0).cut.ultra
  obtain ⟨γ,_,hv⟩ := ultra_tcf_indexed (a := pairedRow k (fun _ => n))
    (fun t => rowArray_regular hk (t,n+1)) hw
  have hle := pairedRow_le_of_generator hk hp hB hw hv
    ((hj.walk_hits hh m (n+1) hl).mpr (pairedRow_generator hk hp hB hu ht))
  have hge := pairedRow_le_of_generator hk hp hB hu ht
    ((hj.walk_hits hh m (n+1) (hle.trans_lt hl)).mp (pairedRow_generator hk hp hB hw hv))
  exact le_antisymm hle hge ▸ hv

theorem SaturatedEmission.return_law (h : SaturatedEmission μ B Y₀ i U V)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j) (hB : JechSystem (rowArray k) B)
    (hr : Y₀ 0 ⊆ E) (htop : PrefixTop k E i τ)
    (hu : U.IsUltrafilterDual) (ht : TerminalDefect k μ U τ)
    (hh : ∀ j m, UniversalAnchorKernel μ B Y₀ i (J j m)) (M : Point δ → ℕ) :
    TerminalDefect k μ (U.fubini (scheduledReturn V J M)) τ :=
  (h.schedule hh M).defect hk hp hB hr htop hu ht

end InfinitaryCombinatorics.PCF

/-!
# Stationary schedule data with a genuine common source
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
  {J : Point δ → ℕ → Point δ → Ideal (Point δ)}
  {M : Point δ → ℕ} {Z₀ : Point δ → Ideal (Point δ)}
/-- The source is concentrated on the actual intersection and the
admissible kernel class is nonempty. -/
structure SiteScheduleWitness (k : Point δ → Cardinal.{u}) (μ : Cardinal.{u})
    (B : Cardinal.{u} → Set (Point δ × ℕ)) (Y₀ : ℕ → Set (Point δ))
    (i : Point δ) (τ : Cardinal.{u}) (U : Ideal (Point δ))
    (V : Point δ → Ideal (Point δ)) : Prop where
  source : CutLaw (⋂ l, Y₀ l) i U
  defect : TerminalDefect k μ U τ
  kernel : ∃ Z, UniversalAnchorKernel μ B Y₀ i Z
  emission : SaturatedEmission μ B Y₀ i U V
  returned : ∀ J : Point δ → ℕ → Point δ → Ideal (Point δ),
    (∀ j m, UniversalAnchorKernel μ B Y₀ i (J j m)) → ∀ M,
      TerminalDefect k μ (U.fubini (scheduledReturn V J M)) τ

theorem PanelStack.site_schedule (h : PanelStack k μ B R Y₀)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hw : ∀ j, pseudopower (omegaStep (k j)) = Order.succ (omegaStep (k j)))
    (hB : JechSystem (rowArray k) B) (hr : R ⊆ E) (hdm : DominantTrace k μ B E R)
    (hU : CutLaw T i U) (ht : TerminalDefect k μ U τ)
    (hT : T ⊆ ⋂ l, Y₀ l) (hV : TerminalPanel k μ B T i U V b) :
    ∃ Z, SiteScheduleWitness k μ B Y₀ i τ U Z := by
  have hu := hU.enlarge hT
  have h0 := hu.enlarge (iInter_subset _ 0)
  have hh : TerminalPanel k μ B (⋂ l, Y₀ l) i U V b := by
    refine ⟨fun j => (hV.law j).enlarge hT,hV.value,?_⟩
    apply U.eventually_mono hV.anchored
    rintro j ⟨X,hX,hx⟩
    exact ⟨X,hX.trans hT,hx⟩
  obtain ⟨Z,hz⟩ := hh.saturated_emission hk hw hB
  have htop := (hdm _ _ _ (h0.enlarge (h.sub 0)) ht).2.1
  exact ⟨Z,hu,ht,h.universal_kernel hk hw hB h0,hz,fun _ hj =>
    hz.return_law hk hp hB ((h.sub 0).trans hr) htop hu.ultra ht hj⟩

end InfinitaryCombinatorics.PCF

/-!
# Stationary many true source laws admitting arbitrary site schedules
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
  {J : Point δ → ℕ → Point δ → Ideal (Point δ)}
  {M : Point δ → ℕ} {Z₀ : Point δ → Ideal (Point δ)}
theorem ReceiverData.stationary_schedules (h : ReceiverData k μ C D B P r f)
    (hf : FiniteRowClub k μ) (hm : μ.IsSingular) (hd : δ.IsRegular) (hu : ℵ₀ < δ)
    (hk : ∀ j, δ < k j) (hg : StrictMono k) (hc : ContinuousBelow k)
    (hw : ∀ j, pseudopower (omegaStep (k j)) = Order.succ (omegaStep (k j)))
    (hb : ∀ j, k j < μ) (he : ∀ ξ < μ, ∃ j, ξ < k j)
    (hbad : ¬ OmegaOneClub k μ) (hRE : R ⊆ E) (hED : E ⊆ D)
    (hR : IsClub R) (hdm : DominantTrace k μ B E R) :
    ∃ Y₀, PanelStack k μ B R Y₀ ∧ IsClub (⋂ l, Y₀ l) ∧
      PcfProject.Stationary {i ∈ (⋂ l, Y₀ l) | ∃ U τ V, SiteScheduleWitness k μ B Y₀ i τ U V} := by
  obtain ⟨Y,hy,hY⟩ := h.panel_stack hd hu hk hg hc hw hR (hRE.trans hED)
  have hsub := (iInter_subset Y 0).trans (hy.sub 0)
  obtain ⟨T,hT,ht,hr⟩ := h.reflect_subclub hd hu hk hg hc hw hY (hsub.trans (hRE.trans hED))
  obtain ⟨Q,hQ,_,_,hs⟩ := hf.stationary_terminal_cuts hm hd hu hk hb hg hc he hw hbad ht
  refine ⟨Y,hy,hY,stationary_mono ?_ hs⟩
  rintro i ⟨hi,_,X,hX,_,_,τ,hlo,hn,_,_,U,hU,hτ,_⟩
  have hit := strictLimitPoints_subset_of_dirSupClosed ht.dirSupClosed
    (strictLimitPoints_mono hQ hi)
  have h0 (j) := (hu.trans (hk j)).le
  have hp (j) := (mk_ord_toType δ).trans_lt (hk j)
  have hu' := hU.enlarge (hX.trans hQ)
  obtain ⟨V,b,hv⟩ := hr.panel h0 hit hT hu'
  obtain ⟨Z,hz⟩ := hy.site_schedule h0 hp hw h.system hRE hdm (hu'.enlarge hT)
    (τ := τ) ⟨hlo,hn,hτ⟩ Subset.rfl hv
  exact ⟨hT hit,U,τ,Z,hz⟩

end InfinitaryCombinatorics.PCF

/-!
# Exact uncapped iterated products at site-dependent heights on a persistent floor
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
  {J : Point δ → ℕ → Point δ → Ideal (Point δ)}
  {M : Point δ → ℕ} {Z₀ : Point δ → Ideal (Point δ)}
def SiteValues (k : Point δ → Cardinal.{u}) (M : Point δ → ℕ)
    (V : Point δ → Ideal (Point δ)) (b : Point δ → Cardinal.{u}) : Prop :=
  ∀ j, HasTrueCofinality (frame (pairedRow k (fun _ => M j)) (V j)) (length (b j))

theorem SaturatedEmission.values (h : SaturatedEmission μ B Y₀ i U V)
    (hk : ∀ j, ℵ₀ ≤ k j) (M : Point δ → ℕ) :
    ∃ b, SiteValues k M V b := by
  choose b _ hb using fun j => ultra_tcf_indexed (a := pairedRow k (fun _ => M j))
    (fun t => rowArray_regular hk (t,M j+1)) (h.law j 0).ultra
  exact ⟨b,hb⟩

theorem SaturatedEmission.values_regular (h : SaturatedEmission μ B Y₀ i U V)
    (hk : ∀ j, ℵ₀ ≤ k j) (hb : SiteValues k M V b) (j) : (b j).IsRegular := by
  obtain ⟨ν,hν,hv⟩ := ultra_tcf_indexed (a := pairedRow k (fun _ => M j))
    (fun t => rowArray_regular hk (t,M j+1)) (h.law j 0).ultra
  exact unique_tcf _ hv (hb j) ▸ hν

/-- The row N(j) is chosen at the emitting site, not the receiving one.
Both the scheduled values and their true outer product are preserved. -/
theorem SiteScheduleWitness.floor_product (h : SiteScheduleWitness k μ B Y₀ i τ U V)
    (hy : FloorPanelStack k μ B R d Y₀)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hB : JechSystem (rowArray k) B) (hr : R ⊆ E) (hdm : DominantTrace k μ B E R)
    (hh : ∀ j m, UniversalAnchorKernel μ B Y₀ i (J j m))
    {N₀ : Point δ → ℕ} (hN : ∀ j, d ≤ N₀ j)
    {b' : Point δ → Cardinal.{u}} (hb : SiteValues k N₀ V b)
    (hb' : SiteValues k N₀ (scheduledReturn V J M) b') :
    U.Eventually (fun j => b j = b' j) ∧
      ∀ ρ : Cardinal.{u}, HasTrueCofinality (frame b U) (length ρ) →
        HasTrueCofinality (frame b' U) (length ρ) := by
  have h0 := h.source.enlarge (iInter_subset Y₀ 0)
  have ht := (hdm _ _ _ (h0.enlarge (hy.sub 0)) h.defect).2.1
  have hle (j) : b j < μ := by
    have hx := h.emission.law j 0
    obtain ⟨γ,_,hγ⟩ := ultra_tcf_indexed (a := horizontalRow k 0)
      (fun t => rowArray_regular hk (t,0)) hx.ultra
    have hs := ht.2 _ ((hx.enlarge ((hy.sub 0).trans hr)).on_prefix hγ)
    exact ((hy.plateau 0).pure_le_terminal hk hp hB hx hγ (hN j) (hb j)).trans_lt
      (hs.trans_lt h.defect.below)
  have he : U.Eventually (fun j => b j = b' j) :=
    U.eventually_mono (h.emission.site_readings hk hp hB) fun j hj =>
      unique_tcf _ (hj _ (hh j) (M j) (N₀ j) (b j) (hle j) (hb j)) (hb' j)
  refine ⟨he,?_⟩
  intro ρ hρ
  have hreg := h.emission.values_regular hk hb
  obtain ⟨σ,hσ,hσ'⟩ := ultra_tcf_indexed hreg h.source.ultra
  exact tcf_of_eventual_eq hreg ((h.emission.schedule hh M).values_regular hk hb')
    h.source.ultra.1 (unique_tcf _ hσ' hρ ▸ hσ) he hρ

end InfinitaryCombinatorics.PCF

/-!
# On a persistent floor the scheduled construction occurs at stationarily many cuts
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
  {J : Point δ → ℕ → Point δ → Ideal (Point δ)}
  {M : Point δ → ℕ} {Z₀ : Point δ → Ideal (Point δ)}
theorem PersistentFloor.schedules (h : PersistentFloor k μ B R d)
    (hr : ReceiverData k μ C D B P r f)
    (hd : δ.IsRegular) (hu : ℵ₀ < δ) (hk : ∀ j, δ < k j) (hg : StrictMono k)
    (hc : ContinuousBelow k)
    (hw : ∀ j, pseudopower (omegaStep (k j)) = Order.succ (omegaStep (k j)))
    (hRE : R ⊆ E) (hED : E ⊆ D) (hR : IsClub R) (hdm : DominantTrace k μ B E R) :
    ∃ Y₀, FloorPanelStack k μ B R d Y₀ ∧
      PcfProject.Stationary {i ∈ R | ∃ U τ V, SiteScheduleWitness k μ B Y₀ i τ U V} := by
  obtain ⟨Y,hy,A,hA,ha,hsub⟩ := h.stack hr hd hu hk hg hc (hRE.trans hED) hR
  have hp := h.plateau hr hd hu hk hg hc (hRE.trans hED) hA ha
  obtain ⟨D',hD',hd'⟩ := hp.anchor_step hd hu hk hr.system
  refine ⟨Y,hy,?_⟩
  by_contra hn
  obtain ⟨X,hX,hx⟩ := (not_stationary_iff_exists_club_avoids _).mp hn
  have hcf := cof_ord_toType_ne_aleph0_of_isRegular_of_aleph0_lt hd hu
  obtain ⟨i,U,τ,hU,ht⟩ := h ((A ∩ X) ∩ D') ((inter_subset_left.trans inter_subset_left).trans hA)
    ((ha.inter hcf hX).inter hcf hD')
  have hi := strictLimitPoints_subset_of_dirSupClosed (ha.inter hcf hX).dirSupClosed
    (hU.enlarge (E := A ∩ X) fun _ h' => h'.1.1).strict_limit
  have hY : CutLaw (terminalFloor k B A d ∩ D') i U := hU.enlarge
    fun _ h' => ⟨⟨h'.1.1.1,h'.2⟩,h'.1.2⟩
  obtain ⟨V,b,hv⟩ := hd' i U hY
  obtain ⟨Z,hz⟩ := hy.toPanelStack.site_schedule (fun j => (hu.trans (hk j)).le)
    (fun j => (mk_ord_toType δ).trans_lt (hk j)) hw hr.system hRE hdm
    (hY.enlarge inter_subset_left) ht hsub hv
  exact hx i hi.2 ⟨hA hi.1,U,τ,Z,hz⟩

end InfinitaryCombinatorics.PCF

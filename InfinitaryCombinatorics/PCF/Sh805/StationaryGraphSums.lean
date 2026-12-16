import InfinitaryCombinatorics.PCF.Sh805.MenuGeneratorUnion

/-!
# Index finite low screens inside the universe of the original sites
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
  {N₀ : Point δ → ℕ} {F₀ : Finset Cardinal.{u}} {e : ℕ → ℕ}
  {X₀ : Type u} {A₀ : Set (Point δ × ℕ)} {t₀ : X₀ → Cardinal.{u}}
def screenUnion (B : Cardinal.{u} → Set (Point δ × ℕ)) (F₀ : Finset Cardinal.{u}) :
    Set (Point δ × ℕ) := {x | ∃ γ ∈ F₀, x ∈ B γ}

/-- Index by subsets of the actual row array, not by a larger universe of
arbitrary cardinals. Choose one finite generating list per index. -/
abbrev ScreenIndex (B : Cardinal.{u} → Set (Point δ × ℕ)) (τ : Cardinal.{u}) :=
  {S : Set (Point δ × ℕ) // ∃ F : Finset Cardinal.{u}, (∀ γ ∈ F, γ < τ) ∧ S = screenUnion B F}

noncomputable section

def ScreenIndex.labels (x : ScreenIndex B τ) := x.property.choose

theorem ScreenIndex.low (x : ScreenIndex B τ) : ∀ γ ∈ x.labels, γ < τ := x.property.choose_spec.1

theorem ScreenIndex.same (x : ScreenIndex B τ) : x.val = screenUnion B x.labels := x.property.choose_spec.2

def ScreenIndex.ofLabels (hf : ∀ γ ∈ F₀, γ < τ) : ScreenIndex B τ :=
  ⟨screenUnion B F₀,F₀,hf,rfl⟩

def ScreenIndex.cone (x : ScreenIndex B τ) : Set (ScreenIndex B τ) := {y | x.val ⊆ y.val}

theorem ScreenIndex.directed (x y : ScreenIndex B τ) : ∃ z : ScreenIndex B τ, z.cone ⊆ x.cone ∩ y.cone := by
  classical
  have hl : ∀ γ ∈ x.labels ∪ y.labels, γ < τ :=
    fun γ h => (Finset.mem_union.mp h).elim (x.low γ) (y.low γ)
  refine ⟨ScreenIndex.ofLabels (B := B) hl,?_⟩
  intro t ht
  constructor
  · intro a ha
    obtain ⟨γ,hγ,hg⟩ := (congrArg (fun S => a ∈ S) x.same).mp ha
    exact ht ⟨γ,Finset.mem_union_left _ hγ,hg⟩
  intro a ha
  obtain ⟨γ,hγ,hg⟩ := (congrArg (fun S => a ∈ S) y.same).mp ha
  exact ht ⟨γ,Finset.mem_union_right _ hγ,hg⟩

end

end InfinitaryCombinatorics.PCF

/-!
# Bound the raw graph carrier by the size of the cut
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
  {N₀ : Point δ → ℕ} {F₀ : Finset Cardinal.{u}} {e : ℕ → ℕ}
  {X₀ : Type u} {A₀ : Set (Point δ × ℕ)} {t₀ : X₀ → Cardinal.{u}}
def screenCarrier (i : Point δ) : Set (Point δ × ℕ) :=
  range fun z : Iio i × ℕ => (z.1.val,z.2+1)

theorem screenCarrier_size (hk : ℵ₀ ≤ κ) (hi : #(Iio i) ≤ κ) : #(screenCarrier i) ≤ κ := by
  apply mk_range_le.trans
  simp only [mk_prod,mk_nat,lift_uzero,lift_aleph0]
  exact (mul_le_mul' hi hk).trans_eq (mul_eq_self hk)

theorem screenCarrier_conull (h : CutLaw C i W) (g : Point δ → ℕ) :
    (heightLaw W (fun t n => (t,n+1)) g).Eventually (· ∈ (screenCarrier i)) :=
  W.eventually_mono h.sites fun t ht => ⟨(⟨t,ht.2⟩,g t),rfl⟩

theorem ScreenIndex.omit (hγ : γ < τ) :
    ∃ x : ScreenIndex B τ, ∀ y ∈ x.cone, B γ ⊆ screenUnion B y.labels := by
  classical
  have hs : ∀ ν ∈ ({γ} : Finset Cardinal.{u}), ν < τ := by simpa using hγ
  refine ⟨ScreenIndex.ofLabels hs,?_⟩
  intro y hy t ht
  rw [← y.same]
  exact hy ⟨γ,Finset.mem_singleton_self _,ht⟩

end InfinitaryCombinatorics.PCF

/-!
# Independent schedules on a fixed outer product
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
  {N₀ : Point δ → ℕ} {F₀ : Finset Cardinal.{u}} {e : ℕ → ℕ}
  {X₀ : Type u} {A₀ : Set (Point δ × ℕ)} {t₀ : X₀ → Cardinal.{u}}
  {G₀ : X₀ → Finset Cardinal.{u}} {L₀ : Ideal X₀}
noncomputable section

/-- Use actual receiving sites, with a schedule varying across graphs
as well as across emitting sites and walk steps. -/
def screenSignal (B : Cardinal.{u} → Set (Point δ × ℕ))
    (W : Ideal (Point δ)) (F : Finset Cardinal.{u}) (d : ℕ) : Ideal (Point δ × ℕ) :=
  heightLaw W (fun t n => (t,n+1)) (screenHeight B F d)

end

theorem ScheduledGraphValue.signal
    (h : ScheduledGraphValue k μ B Y₀ i U V (screenHeight B F₀ d) ν)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hs : SaturatedEmission μ B Y₀ i U V) (hu : U.IsUltrafilterDual)
    (hh : ∀ j m, UniversalAnchorKernel μ B Y₀ i (J j m)) (M : Point δ → ℕ) :
    HasTrueCofinality (frame (rowArray k)
      (screenSignal B (U.fubini (scheduledReturn V J M)) F₀ d)) (length ν) :=
  (raw_height_iff hk hp ((hs.schedule hh M).join hu 0).ultra _ _).mpr (h.stable J hh M)

theorem screenSignal_ultra (hu : W.IsUltrafilterDual) :
    (screenSignal B W F₀ d).IsUltrafilterDual :=
  hu.pushforward _

end InfinitaryCombinatorics.PCF

/-!
# Each screen has a genuine value at the original product law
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
  {N₀ : Point δ → ℕ} {F₀ : Finset Cardinal.{u}} {e : ℕ → ℕ}
  {X₀ : Type u} {A₀ : Set (Point δ × ℕ)} {t₀ : X₀ → Cardinal.{u}}
  {G₀ : X₀ → Finset Cardinal.{u}} {L₀ : Ideal X₀}
theorem ScheduledGraphValue.initial_signal
    (h : ScheduledGraphValue k μ B Y₀ i U V (screenHeight B F₀ d) ν)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hs : SaturatedEmission μ B Y₀ i U V) (hu : U.IsUltrafilterDual) :
    HasTrueCofinality (frame (rowArray k) (screenSignal B (U.fubini V) F₀ d)) (length ν) :=
  (raw_height_iff hk hp (hs.join hu 0).ultra _ _).mpr h.initial

/-- To avoid a low label, it suffices to cover its generator, not
necessarily to name it in the chosen finite list. -/
theorem ScreenGraphMenu.outside
    (h : ScreenGraphMenu k μ B Y₀ i U V τ F₀ d)
    (hu : (U.fubini V).IsUltrafilterDual)
    (hcov : B γ ⊆ screenUnion B F₀) :
    (screenSignal B (U.fubini V) F₀ d).Small (· ∈ (B γ)) := by
  let W := screenSignal B (U.fubini V) F₀ d
  have hw : W.IsUltrafilterDual := screenSignal_ultra hu
  apply (hw.small_iff_not_eventually _).mpr
  intro hh
  change (U.fubini V).Eventually (fun t => (t,screenHeight B F₀ d t+1) ∈ B γ) at hh
  apply hu.1.not_eventually_false
  apply (U.fubini V).eventually_mono ((U.fubini V).eventually_and h.clear hh)
  intro t ht
  obtain ⟨ν,hν,hmem⟩ := hcov ht.2
  exact ht.1.2 ν hν hmem

end InfinitaryCombinatorics.PCF

/-!
# A directed system of actual decoded graphs localizes the true terminal value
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
  {N₀ : Point δ → ℕ} {F₀ : Finset Cardinal.{u}} {e : ℕ → ℕ}
  {X₀ : Type u} {A₀ : Set (Point δ × ℕ)} {t₀ : X₀ → Cardinal.{u}}
  {G₀ : X₀ → Finset Cardinal.{u}} {L₀ : Ideal X₀}
/-- Each cone suffices, even though the screens index arbitrary
subsets of the row array. Width is charged only to the given cut. -/
theorem SiteScheduleWitness.screen_limit
    (h : SiteScheduleWitness k μ B Y₀ i τ U V)
    (hY : TracePlateau k μ B (Y₀ 0) d₀)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hw : ∀ j, pseudopower (omegaStep (k j)) = Order.succ (omegaStep (k j)))
    (hB : JechSystem (rowArray k) B) (H₀ : Finset Cardinal.{u} → ℕ)
    (hd : ∀ F, d₀ ≤ H₀ F)
    (hkκ : ℵ₀ ≤ κ) (hi : #(Iio i) ≤ κ) (hpκ : ∀ z, κ < rowArray k z)
    {v : ScreenIndex B τ → Cardinal.{u}}
    (ht : ∀ x : ScreenIndex B τ,
      ScheduledGraphValue k μ B Y₀ i U V (screenHeight B x.labels (H₀ x.labels)) (v x))
    (x₀ : ScreenIndex B τ) : SmallOn v κ x₀.cone τ := by
  letI : Nonempty (ScreenIndex B τ) := ⟨x₀⟩
  have hu := h.emission.join h.source.ultra 0
  let W (x : ScreenIndex B τ) := screenSignal B (U.fubini V) x.labels (H₀ x.labels)
  have hl (γ) (hγ : γ < τ) : ∃ x : ScreenIndex B τ, ∀ y ∈ x.cone, (W y).Small (· ∈ (B γ)) := by
    obtain ⟨x,hx⟩ := ScreenIndex.omit (B := B) hγ
    exact ⟨x,fun y hy => (h.menu hY hk hp hw hB y.low (hd _)).outside hu.ultra (hx y hy)⟩
  exact smallOn_of_generator_limit (V := W) (b := v)
    ScreenIndex.cone (fun x => ⟨x,Subset.rfl⟩) ScreenIndex.directed
    hkκ (screenCarrier_size hkκ hi) (rowArray_regular hk) hpκ
    (rowArray_progressive hk hp) hB (fun _ => screenSignal_ultra hu.ultra)
    (fun x => (ht x).initial_signal hk hp h.emission h.source.ultra)
    (fun x => screenCarrier_conull hu (screenHeight B x.labels (H₀ x.labels)))
    (fun x => h.screen_top hY hk hp hB (hd _) x.labels) hl x₀

end InfinitaryCombinatorics.PCF

/-!
# The very same outer law works across every coordinatewise schedule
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
  {N₀ : Point δ → ℕ} {F₀ : Finset Cardinal.{u}} {e : ℕ → ℕ}
  {X₀ : Type u} {A₀ : Set (Point δ × ℕ)} {t₀ : X₀ → Cardinal.{u}}
  {G₀ : X₀ → Finset Cardinal.{u}} {L₀ : Ideal X₀}
  {d₁ : X₀ → ℕ} {H₀ : Finset Cardinal.{u} → ℕ}
noncomputable section

def scheduledScreenSum (B : Cardinal.{u} → Set (Point δ × ℕ))
    (U : Ideal (Point δ)) (V : Point δ → Ideal (Point δ))
    (G : X₀ → Finset Cardinal.{u}) (a : X₀ → ℕ) (L : Ideal X₀)
    (J : X₀ → Point δ → ℕ → Point δ → Ideal (Point δ))
    (M : X₀ → Point δ → ℕ) : Ideal (Point δ × ℕ) :=
  L.fubini fun x => screenSignal B (U.fubini (scheduledReturn V (J x) (M x))) (G x) (a x)

end

theorem ScheduledGraphValue.stable_sum
    (ht : ∀ x : X₀, ScheduledGraphValue k μ B Y₀ i U V
      (screenHeight B (G₀ x) (d₁ x)) (t₀ x))
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hs : SaturatedEmission μ B Y₀ i U V) (hu : U.IsUltrafilterDual)
    (hpX : ∀ z, #X₀ < rowArray k z)
    (hL : L₀.IsUltrafilterDual) (ho : HasTrueCofinality (frame t₀ L₀) (length τ))
    (J : X₀ → Point δ → ℕ → Point δ → Ideal (Point δ))
    (hh : ∀ x j m, UniversalAnchorKernel μ B Y₀ i (J x j m))
    (M : X₀ → Point δ → ℕ) :
    HasTrueCofinality (frame (rowArray k)
      (scheduledScreenSum B U V G₀ d₁ L₀ J M)) (length τ) :=
  fubini_tcf (rowArray_regular hk) hpX
    (fun x => screenSignal B (U.fubini (scheduledReturn V (J x) (M x))) (G₀ x) (d₁ x))
    (fun x => screenSignal_ultra (((hs.schedule (hh x) (M x)).join hu 0).ultra))
    (fun x => (ht x).signal hk hp hs hu (hh x) (M x)) hL ho

end InfinitaryCombinatorics.PCF

/-!
# A single small screen family with one invariant outer ultrafilter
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
  {N₀ : Point δ → ℕ} {F₀ : Finset Cardinal.{u}} {e : ℕ → ℕ}
  {X₀ : Type u} {A₀ : Set (Point δ × ℕ)} {t₀ : X₀ → Cardinal.{u}}
  {G₀ : X₀ → Finset Cardinal.{u}} {L₀ : Ideal X₀}
  {d₁ : X₀ → ℕ} {H₀ : Finset Cardinal.{u} → ℕ}
/-- A *small* family of genuine graphs. Each member refines the
prescribed screen in the sense of covering its entire generator
union. The lower starting row may depend on the member's own screen.
The family, component values and outer law precede the schedules. -/
structure ReturnedHeightFamily (k : Point δ → Cardinal.{u}) (μ : Cardinal.{u})
    (B : Cardinal.{u} → Set (Point δ × ℕ)) (Y₀ : ℕ → Set (Point δ)) (i : Point δ)
    (U : Ideal (Point δ)) (V : Point δ → Ideal (Point δ)) (τ : Cardinal.{u})
    (F₀ : Finset Cardinal.{u}) (H₀ : Finset Cardinal.{u} → ℕ)
    (G₀ : X₀ → Finset Cardinal.{u}) (t₀ : X₀ → Cardinal.{u}) (L₀ : Ideal X₀) : Prop where
  size : #X₀ ≤ max ℵ₀ #(Iio i)
  low : ∀ x, ∀ γ ∈ G₀ x, γ < τ
  refines : ∀ x, screenUnion B F₀ ⊆ screenUnion B (G₀ x)
  avoids : ∀ x, t₀ x ≤ τ ∧ t₀ x ∉ F₀
  value : ∀ x, ScheduledGraphValue k μ B Y₀ i U V
    (screenHeight B (G₀ x) (H₀ (G₀ x))) (t₀ x)
  ultra : L₀.IsUltrafilterDual
  outer : HasTrueCofinality (frame t₀ L₀) (length τ)
  initial : HasTrueCofinality (frame (rowArray k)
    (L₀.fubini fun x => screenSignal B (U.fubini V) (G₀ x) (H₀ (G₀ x)))) (length τ)
  returned : ∀ J : X₀ → Point δ → ℕ → Point δ → Ideal (Point δ),
    (∀ x j m, UniversalAnchorKernel μ B Y₀ i (J x j m)) → ∀ M : X₀ → Point δ → ℕ,
      HasTrueCofinality (frame (rowArray k)
        (scheduledScreenSum B U V G₀ (H₀ ∘ G₀) L₀ J M)) (length τ)

theorem ReturnedHeightFamily.size_lt
    (h : ReturnedHeightFamily k μ B Y₀ i U V τ F₀ H₀ G₀ t₀ L₀)
    (hu : ℵ₀ < δ) : #X₀ < δ := by
  have ho : #(Iio i) < δ := (mk_Iio_lt i (by simp)).trans_eq (mk_ord_toType δ)
  exact h.size.trans_lt (max_lt hu ho)

end InfinitaryCombinatorics.PCF

/-!
# Recover the terminal value by genuine decoded graphs on every screen cone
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
  {N₀ : Point δ → ℕ} {F₀ : Finset Cardinal.{u}} {e : ℕ → ℕ}
  {X₀ : Type u} {A₀ : Set (Point δ × ℕ)} {t₀ : X₀ → Cardinal.{u}}
  {G₀ : X₀ → Finset Cardinal.{u}} {L₀ : Ideal X₀}
  {d₁ : X₀ → ℕ} {H₀ : Finset Cardinal.{u} → ℕ}
theorem SiteScheduleWitness.return_spectrum
    (h : SiteScheduleWitness k μ B Y₀ i τ U V)
    (hY : TracePlateau k μ B (Y₀ 0) d₀)
    (hu : ℵ₀ < δ) (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hw : ∀ j, pseudopower (omegaStep (k j)) = Order.succ (omegaStep (k j)))
    (hB : JechSystem (rowArray k) B) (hf : ∀ γ ∈ F₀, γ < τ)
    (hd : ∀ F, d₀ ≤ H₀ F) :
    ∃ (X : Type u) (G : X → Finset Cardinal.{u}) (v : X → Cardinal.{u}) (L : Ideal X),
      ReturnedHeightFamily k μ B Y₀ i U V τ F₀ H₀ G v L := by
  classical
  let κ := max ℵ₀ #(Iio i)
  have hκ : κ < δ := max_lt hu ((mk_Iio_lt i (by simp)).trans_eq (mk_ord_toType δ))
  have hpκ (z) : κ < rowArray k z := by
    have hl : #(Point δ) ≤ #(Point δ × ℕ) :=
      mk_le_of_injective (f := fun t => (t,0)) fun _ _ h => congrArg Prod.fst h
    exact (hκ.trans_eq (mk_ord_toType δ).symm).trans_le hl |>.trans (rowArray_progressive hk hp z)
  choose v hv _ ht using fun x : ScreenIndex B τ =>
    (h.menu hY hk hp hw hB x.low (hd x.labels)).avoid
  let x₀ : ScreenIndex B τ := ScreenIndex.ofLabels hf
  have hs := h.screen_limit hY hk hp hw hB H₀ hd (le_max_left _ _)
    (le_max_right _ _) hpκ ht x₀
  let W (x : ScreenIndex B τ) := screenSignal B (U.fubini V) x.labels (H₀ x.labels)
  have hU := (h.emission.join h.source.ultra 0).ultra
  have hW (x) : (W x).IsUltrafilterDual := screenSignal_ultra hU
  obtain ⟨X,hX,hsize,L,hL,hvL,hwL⟩ := hs.fubini (rowArray_regular hk) hpκ hW
    (fun x => (ht x).initial_signal hk hp h.emission h.source.ultra)
  have hr (x : X) : screenUnion B F₀ ⊆ screenUnion B x.val.labels := by
    rw [← x.val.same]
    exact hX x.property
  refine ⟨X,fun x => x.val.labels,fun x => v x.val,L,hsize,fun x => x.val.low,hr,
    ?_,fun x => ht x.val,hL,hvL,hwL,?_⟩
  · intro x
    refine ⟨hv x.val,?_⟩
    intro hn
    have hl := pairedRow_generator hk hp hB hU (ht x.val).initial
    have hm := (h.menu hY hk hp hw hB x.val.low (hd x.val.labels)).outside hU
      (γ := v x.val) (fun _ hg => hr x ⟨_,hn,hg⟩)
    exact (hW x.val).not_small_and_compl_small _ ⟨hm,hl⟩
  exact ScheduledGraphValue.stable_sum (G₀ := fun x : X => x.val.labels)
    (d₁ := fun x : X => H₀ x.val.labels) (fun x => ht x.val) hk hp h.emission h.source.ultra
    (fun z => hsize.trans_lt (hpκ z)) hL hvL

end InfinitaryCombinatorics.PCF

/-!
# Stationarily many cuts with uniform small decoded-graph sums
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
  {N₀ : Point δ → ℕ} {F₀ : Finset Cardinal.{u}} {e : ℕ → ℕ}
  {X₀ : Type u} {A₀ : Set (Point δ × ℕ)} {t₀ : X₀ → Cardinal.{u}}
  {G₀ : X₀ → Finset Cardinal.{u}} {L₀ : Ideal X₀}
  {d₁ : X₀ → ℕ} {H₀ : Finset Cardinal.{u} → ℕ}
theorem PersistentFloor.graph_sums (h : PersistentFloor k μ B R d₀)
    (hr : ReceiverData k μ C D B P r f)
    (hd : δ.IsRegular) (hu : ℵ₀ < δ) (hk : ∀ j, δ < k j) (hg : StrictMono k)
    (hc : ContinuousBelow k)
    (hw : ∀ j, pseudopower (omegaStep (k j)) = Order.succ (omegaStep (k j)))
    (hRE : R ⊆ E) (hED : E ⊆ D) (hR : IsClub R) (hdm : DominantTrace k μ B E R) :
    ∃ Y₀, FloorPanelStack k μ B R d₀ Y₀ ∧ PcfProject.Stationary {i ∈ R |
      ∃ U τ V, SiteScheduleWitness k μ B Y₀ i τ U V ∧
        ∀ F : Finset Cardinal.{u}, (∀ γ ∈ F, γ < τ) →
        ∀ H : Finset Cardinal.{u} → ℕ, (∀ G, d₀ ≤ H G) →
        ∃ (X : Type u) (G : X → Finset Cardinal.{u}) (v : X → Cardinal.{u}) (L : Ideal X),
          ReturnedHeightFamily k μ B Y₀ i U V τ F H G v L} := by
  obtain ⟨Y,hY,hs⟩ := h.schedules hr hd hu hk hg hc hw hRE hED hR hdm
  refine ⟨Y,hY,stationary_mono ?_ hs⟩
  rintro i ⟨hi,U,τ,V,hv⟩
  exact ⟨hi,U,τ,V,hv,fun _ hf _ hm => hv.return_spectrum (hY.plateau 0) hu
    (fun j => (hu.trans (hk j)).le) (fun j => (mk_ord_toType δ).trans_lt (hk j))
    hw hr.system hf hm⟩

end InfinitaryCombinatorics.PCF

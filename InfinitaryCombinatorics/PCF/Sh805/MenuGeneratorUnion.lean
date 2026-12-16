import InfinitaryCombinatorics.PCF.Sh805.PersistentFloorSchedules

/-!
# A finite screen of low labels at a fixed height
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

theorem clearsScreen_eventually_iff (hu : U.IsUltrafilterDual) :
    U.Eventually (clearsScreen B F₀ d n) ↔
      d ≤ n ∧ ∀ γ ∈ F₀, ¬ U.Eventually fun j => (j,n+1) ∈ B γ := by
  constructor
  · intro h
    refine ⟨?_,?_⟩
    · by_contra ht
      exact hu.1.not_eventually_of_forall_not (fun _ hj => ht hj.1) h
    intro γ hγ he
    exact hu.1.not_eventually_of_forall_not
      (fun _ hj => hj.1.2 _ hγ hj.2) (U.eventually_and h he)
  · rintro ⟨ha,hb⟩
    have ht := finite_site_tests (U := U) (F := F₀)
      (P₁ := fun γ j => (j,n+1) ∉ B γ)
      (fun γ hγ => (hu.eventually_or_eventually_not _).resolve_left (hb γ hγ))
    exact U.eventually_mono ht fun _ hj => ⟨ha,hj⟩

end InfinitaryCombinatorics.PCF

/-!
# Decode the first successful test at the receiving site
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
/-- Use the floor as total fallback only when no height works. -/
noncomputable def screenHeight (B : Cardinal.{u} → Set (Point δ × ℕ))
    (F₀ : Finset Cardinal.{u}) (d : ℕ) (j : Point δ) : ℕ := by
  classical
  exact if h : ∃ n, clearsScreen B F₀ d n j then Nat.find h else d

theorem floor_le_screenHeight (j : Point δ) : d ≤ screenHeight B F₀ d j := by
  classical
  unfold screenHeight
  split
  · rename_i h
    exact (Nat.find_spec h).1
  exact le_rfl

theorem first_screen_height (h : clearsScreen B F₀ d n j)
    (hl : ∀ m < n, ¬ clearsScreen B F₀ d m j) :
    screenHeight B F₀ d j = n := by
  classical
  have he : ∃ m, clearsScreen B F₀ d m j := ⟨_,h⟩
  rw [screenHeight,dif_pos he]
  exact le_antisymm (Nat.find_min' he h)
    (le_of_not_gt (fun hm => hl _ hm (Nat.find_spec he)))

theorem law_first_screen_height (hu : U.IsUltrafilterDual)
    (h : U.Eventually (clearsScreen B F₀ d n))
    (hl : ∀ m < n, ¬ U.Eventually (clearsScreen B F₀ d m)) :
    U.Eventually fun t => screenHeight B F₀ d t = n := by
  have hs := finite_site_tests (U := U) (F := Finset.range n)
    (P₁ := fun m t => ¬ clearsScreen B F₀ d m t)
    (fun m hm => (hu.eventually_or_eventually_not _).resolve_left
      (hl m (Finset.mem_range.mp hm)))
  exact U.eventually_mono (U.eventually_and h hs) fun _ ht =>
    first_screen_height ht.1 fun _ hm => ht.2 _ (Finset.mem_range.mpr hm)

end InfinitaryCombinatorics.PCF

/-!
# An omitted terminal coordinate forces a finite exit within every anchored law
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

theorem ReflectingSiteLaw.clear (h : ReflectingSiteLaw μ B C i j W)
    (hf : ∀ γ ∈ F₀, γ < μ) (he : clearsScreen B F₀ d n j) :
    W.Eventually (clearsScreen B F₀ d n) :=
  (clearsScreen_eventually_iff h.cut.ultra).mpr
    ⟨he.1,fun γ hγ hh => he.2 γ hγ (h.reflect _ _ (hf γ hγ) hh)⟩

end InfinitaryCombinatorics.PCF

/-!
# One finite exit code for all walks based at an emitting site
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
def ExitAt (B : Cardinal.{u} → Set (Point δ × ℕ)) (F₀ : Finset Cardinal.{u})
    (d n : ℕ) (W : Ideal (Point δ)) : Prop :=
  W.Eventually fun t => screenHeight B F₀ d t = n ∧ clearsScreen B F₀ d n t

theorem SaturatedSiteLaw.decode (h : SaturatedSiteLaw μ B Y₀ i j W)
    (hf : ∀ γ ∈ F₀, γ < μ) (ha : ∃ n, clearsScreen B F₀ d n j) :
    ∃ m ≤ screenHeight B F₀ d j, ExitAt B F₀ d m W ∧
      ∀ H : ℕ → Point δ → Ideal (Point δ), (∀ p, UniversalAnchorKernel μ B Y₀ i (H p)) →
        ∀ p, ExitAt B F₀ d m (anchorWalk H W p) := by
  classical
  have hw := (h.legal 0).cut.ultra
  have hx : clearsScreen B F₀ d (screenHeight B F₀ d j) j := by
    rw [screenHeight,dif_pos ha]
    exact Nat.find_spec ha
  have he : ∃ n, W.Eventually (clearsScreen B F₀ d n) :=
    ⟨_,(h.legal 0).clear hf hx⟩
  let m := Nat.find he
  have hm : W.Eventually (clearsScreen B F₀ d m) := Nat.find_spec he
  have hn (n) (hl : n < m) : ¬ W.Eventually (clearsScreen B F₀ d n) := Nat.find_min he hl
  refine ⟨m,Nat.find_min' he ((h.legal 0).clear hf hx),
    W.eventually_and (law_first_screen_height hw hm hn) hm,?_⟩
  intro H hh p
  have hu := ((h.walk hh p).1.legal 0).cut.ultra
  have hs (n) : (anchorWalk H W p).Eventually (clearsScreen B F₀ d n) ↔
      W.Eventually (clearsScreen B F₀ d n) := by
    rw [clearsScreen_eventually_iff hu,clearsScreen_eventually_iff hw]
    exact and_congr_right fun _ => forall_congr' fun γ => forall_congr' fun hγ =>
      not_congr (h.walk_hits hh p (n+1) (hf γ hγ))
  have hd := (hs m).mpr hm
  exact (anchorWalk H W p).eventually_and
    (law_first_screen_height hu hd fun _ hl h' => hn _ hl ((hs _).mp h')) hd

end InfinitaryCombinatorics.PCF

/-!
# Decode every low finite screen after the source-law choice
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
def DecodedHeight (μ : Cardinal.{u}) (B : Cardinal.{u} → Set (Point δ × ℕ))
    (Y₀ : ℕ → Set (Point δ)) (i : Point δ) (U : Ideal (Point δ))
    (V : Point δ → Ideal (Point δ)) (g : Point δ → ℕ) : Prop :=
  U.Eventually fun j => ∃ n ≤ g j, (V j).Eventually (fun t => g t = n) ∧
    ∀ H : ℕ → Point δ → Ideal (Point δ), (∀ p, UniversalAnchorKernel μ B Y₀ i (H p)) →
      ∀ p, (anchorWalk H (V j) p).Eventually (fun t => g t = n)

theorem SiteScheduleWitness.decode (h : SiteScheduleWitness k μ B Y₀ i τ U V)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hw : ∀ j, pseudopower (omegaStep (k j)) = Order.succ (omegaStep (k j)))
    (hB : JechSystem (rowArray k) B) (hf : ∀ γ ∈ F₀, γ < τ) (d : ℕ) :
    DecodedHeight μ B Y₀ i U V (screenHeight B F₀ d) ∧
      (U.fubini V).Eventually (fun t => clearsScreen B F₀ d (screenHeight B F₀ d t) t) := by
  have hs (γ) (hγ : γ ∈ F₀) : U.Eventually fun j => (j,0) ∉ B γ :=
    (h.source.ultra.eventually_or_eventually_not _).resolve_left fun he =>
      (hf γ hγ).not_ge (terminal_le_of_mem hk hp hB h.source.ultra h.defect.value he)
  have he := U.eventually_and h.emission.emit (finite_site_tests hs)
  have ha := U.eventually_mono he fun _ hj => hj.1.decode
    (fun γ hγ => (hf γ hγ).trans h.defect.below)
    (let ⟨a,ha⟩ := missing_screen_tail hk hw hB hj.2 d; ⟨a,ha a le_rfl⟩)
  constructor
  · apply U.eventually_mono ha
    rintro j ⟨n,hn,hv,hh⟩
    exact ⟨n,hn,(V j).eventually_mono hv (fun _ ht => ht.1),fun H hH p =>
      (anchorWalk H (V j) p).eventually_mono (hh H hH p) (fun _ ht => ht.1)⟩
  apply (Ideal.fubini_eventually_iff U V _).mpr
  apply U.eventually_mono ha
  rintro j ⟨n,_,hv,_⟩
  exact (V j).eventually_mono hv fun t ht => by rw [ht.1]; exact ht.2

end InfinitaryCombinatorics.PCF

/-!
# Transport generator hits on a receiving site's own height graph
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
theorem hit_at_constant_height {g : Point δ → ℕ}
    (he : W.Eventually fun t => g t = n) :
    (W.Eventually fun t => (t,e (g t)+1) ∈ B γ) ↔
      (W.Eventually fun t => (t,e n+1) ∈ B γ) := by
  constructor
  · intro h
    exact W.eventually_mono (W.eventually_and he h) fun t ht => ht.1 ▸ ht.2
  intro h
  exact W.eventually_mono (W.eventually_and he h) fun t ht => by rw [ht.1]; exact ht.2

theorem DecodedHeight.graph_hits {g : Point δ → ℕ} (h : DecodedHeight μ B Y₀ i U V g)
    (hs : SaturatedEmission μ B Y₀ i U V)
    (hh : ∀ j m, UniversalAnchorKernel μ B Y₀ i (J j m)) (M : Point δ → ℕ)
    (e : ℕ → ℕ) (hγ : γ < μ) :
    ((U.fubini (scheduledReturn V J M)).Eventually fun t => (t,e (g t)+1) ∈ B γ) ↔
      ((U.fubini V).Eventually fun t => (t,e (g t)+1) ∈ B γ) := by
  have he : U.Eventually fun j =>
      ((scheduledReturn V J M j).Eventually fun t => (t,e (g t)+1) ∈ B γ) ↔
        ((V j).Eventually fun t => (t,e (g t)+1) ∈ B γ) := by
    apply U.eventually_mono (U.eventually_and h (hs.same_site_hits hh M))
    rintro j ⟨⟨n,_,hv,hw⟩,hj⟩
    exact (hit_at_constant_height (hw _ (hh j) (M j))).trans
      ((hj _ _ hγ).trans (hit_at_constant_height hv).symm)
  rw [Ideal.fubini_eventually_iff,Ideal.fubini_eventually_iff]
  exact ⟨fun ht => U.eventually_mono (U.eventually_and he ht) (fun _ h' => h'.1.mp h'.2),
    fun ht => U.eventually_mono (U.eventually_and he ht) (fun _ h' => h'.1.mpr h'.2)⟩

end InfinitaryCombinatorics.PCF

/-!
# A late graph on a floor has its true value below the same terminal bound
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
theorem TracePlateau.graph_le (h : TracePlateau k μ B E d)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hB : JechSystem (rowArray k) B) (hc : CutLaw E i W)
    (ht : TerminalDefect k μ W τ) {g : Point δ → ℕ} (hg : ∀ t, d ≤ g t)
    (hv : HasTrueCofinality (frame (pairedRow k g) W) (length ν)) :
    ν ≤ τ := by
  have he := terminal_generator_large hk hp hB hc.ultra ht.value
  exact pairedRow_le_of_generator hk hp hB hc.ultra hv
    (W.eventually_mono (W.eventually_and hc.sites he) fun t h' =>
      hB.transitive _ (t,0) h'.2 (h.tail t h'.1.1 _ (hg t)))

theorem DecodedHeight.preserve {g : Point δ → ℕ} (h : DecodedHeight μ B Y₀ i U V g)
    (hs : SaturatedEmission μ B Y₀ i U V)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hB : JechSystem (rowArray k) B) (hu : U.IsUltrafilterDual)
    (hh : ∀ j m, UniversalAnchorKernel μ B Y₀ i (J j m)) (M : Point δ → ℕ)
    (hl : ν < μ)
    (hv : HasTrueCofinality (frame (pairedRow k (e ∘ g)) (U.fubini V)) (length ν)) :
    HasTrueCofinality (frame (pairedRow k (e ∘ g)) (U.fubini (scheduledReturn V J M)))
      (length ν) := by
  have h0 := (hs.join hu 0).ultra
  have h1 := ((hs.schedule hh M).join hu 0).ultra
  obtain ⟨ρ,_,hρ⟩ := ultra_tcf_indexed (a := pairedRow k (e ∘ g))
    (fun t => rowArray_regular hk (t,e (g t)+1)) h1
  have hle := pairedRow_le_of_generator hk hp hB h1 hρ
    ((h.graph_hits hs hh M e hl).mpr (pairedRow_generator hk hp hB h0 hv))
  have hge := pairedRow_le_of_generator hk hp hB h0 hv
    ((h.graph_hits hs hh M e (hle.trans_lt hl)).mp (pairedRow_generator hk hp hB h1 hρ))
  exact le_antisymm hle hge ▸ hρ

end InfinitaryCombinatorics.PCF

/-!
# Exact graph values for all schedules and all recodings of a decoded mark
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
structure ScheduledGraphValue (k : Point δ → Cardinal.{u}) (μ : Cardinal.{u})
    (B : Cardinal.{u} → Set (Point δ × ℕ)) (Y₀ : ℕ → Set (Point δ)) (i : Point δ)
    (U : Ideal (Point δ)) (V : Point δ → Ideal (Point δ))
    (g : Point δ → ℕ) (ν : Cardinal.{u}) : Prop where
  initial : HasTrueCofinality (frame (pairedRow k g) (U.fubini V)) (length ν)
  stable : ∀ J : Point δ → ℕ → Point δ → Ideal (Point δ),
    (∀ j m, UniversalAnchorKernel μ B Y₀ i (J j m)) → ∀ M : Point δ → ℕ,
      HasTrueCofinality (frame (pairedRow k g) (U.fubini (scheduledReturn V J M))) (length ν)

theorem SiteScheduleWitness.graph_orbit (h : SiteScheduleWitness k μ B Y₀ i τ U V)
    (hY : TracePlateau k μ B (Y₀ 0) d)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hB : JechSystem (rowArray k) B)
    {g : Point δ → ℕ} (hd : DecodedHeight μ B Y₀ i U V g) (he : ∀ t, d ≤ e (g t)) :
    ∃ ν ≤ τ, ScheduledGraphValue k μ B Y₀ i U V (e ∘ g) ν := by
  obtain ⟨Z,hz⟩ := h.kernel
  have hu := h.source.ultra
  have ht : TerminalDefect k μ (U.fubini V) τ :=
    h.returned (fun _ _ => Z) (fun _ _ => hz) (fun _ => 0)
  have hc := h.emission.join hu 0
  obtain ⟨ν,_,hv⟩ := ultra_tcf_indexed (a := pairedRow k (e ∘ g))
    (fun t => rowArray_regular hk (t,e (g t)+1)) hc.ultra
  have hl := hY.graph_le hk hp hB hc ht he hv
  exact ⟨ν,hl,hv,fun _ hj M => hd.preserve h.emission hk hp hB hu hj M
    (hl.trans_lt ht.below) hv⟩

end InfinitaryCombinatorics.PCF

/-!
# One graph avoiding a complete prescribed finite family of low generators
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
/-- The finite screen is arbitrary, but the same emission and the same
stationary cut work for all such screens. -/
structure ScreenGraphMenu (k : Point δ → Cardinal.{u}) (μ : Cardinal.{u})
    (B : Cardinal.{u} → Set (Point δ × ℕ)) (Y₀ : ℕ → Set (Point δ))
    (i : Point δ) (U : Ideal (Point δ)) (V : Point δ → Ideal (Point δ))
    (τ : Cardinal.{u}) (F₀ : Finset Cardinal.{u}) (d : ℕ) : Prop where
  decoded : DecodedHeight μ B Y₀ i U V (screenHeight B F₀ d)
  clear : (U.fubini V).Eventually (fun t => clearsScreen B F₀ d (screenHeight B F₀ d t) t)
  avoid : ∃ ν ≤ τ, ν ∉ F₀ ∧ ScheduledGraphValue k μ B Y₀ i U V (screenHeight B F₀ d) ν
  recode : ∀ e : ℕ → ℕ, (∀ n ≥ d, d ≤ e n) →
    ∃ ν ≤ τ, ScheduledGraphValue k μ B Y₀ i U V (e ∘ screenHeight B F₀ d) ν

theorem SiteScheduleWitness.menu (h : SiteScheduleWitness k μ B Y₀ i τ U V)
    (hY : TracePlateau k μ B (Y₀ 0) d₀)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hw : ∀ j, pseudopower (omegaStep (k j)) = Order.succ (omegaStep (k j)))
    (hB : JechSystem (rowArray k) B) (hf : ∀ γ ∈ F₀, γ < τ) (hd : d₀ ≤ d) :
    ScreenGraphMenu k μ B Y₀ i U V τ F₀ d := by
  obtain ⟨hx,hc⟩ := h.decode hk hp hw hB hf d
  have hr (e : ℕ → ℕ) (he : ∀ n ≥ d, d ≤ e n) :=
    h.graph_orbit (e := e) hY hk hp hB hx
      (fun t => hd.trans (he _ (floor_le_screenHeight t)))
  refine ⟨hx,hc,?_,hr⟩
  obtain ⟨ν,hl,hv⟩ := hr id (fun _ hn => hn)
  refine ⟨ν,hl,?_,hv⟩
  intro hn
  exact pairedRow_ne_of_avoid hk hp hB (h.emission.join h.source.ultra 0).ultra
    (h := screenHeight B F₀ d) hv.initial
    ((U.fubini V).eventually_mono hc fun _ ht => ht.2 _ hn) rfl

end InfinitaryCombinatorics.PCF

/-!
# A stationary family of full receiving-site graph menus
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
theorem PersistentFloor.graph_menus (h : PersistentFloor k μ B R d₀)
    (hr : ReceiverData k μ C D B P r f)
    (hd : δ.IsRegular) (hu : ℵ₀ < δ) (hk : ∀ j, δ < k j) (hg : StrictMono k)
    (hc : ContinuousBelow k)
    (hw : ∀ j, pseudopower (omegaStep (k j)) = Order.succ (omegaStep (k j)))
    (hRE : R ⊆ E) (hED : E ⊆ D) (hR : IsClub R) (hdm : DominantTrace k μ B E R) :
    ∃ Y₀, FloorPanelStack k μ B R d₀ Y₀ ∧ PcfProject.Stationary {i ∈ R |
      ∃ U τ V, SiteScheduleWitness k μ B Y₀ i τ U V ∧
        ∀ F : Finset Cardinal.{u}, (∀ γ ∈ F, γ < τ) → ∀ d ≥ d₀,
          ScreenGraphMenu k μ B Y₀ i U V τ F d} := by
  obtain ⟨Y,hY,hs⟩ := h.schedules hr hd hu hk hg hc hw hRE hED hR hdm
  refine ⟨Y,hY,stationary_mono ?_ hs⟩
  rintro i ⟨hi,U,τ,V,hv⟩
  exact ⟨hi,U,τ,V,hv,fun _ hf _ hm => hv.menu (hY.plateau 0)
    (fun j => (hu.trans (hk j)).le) (fun j => (mk_ord_toType δ).trans_lt (hk j))
    hw hr.system hf hm⟩

end InfinitaryCombinatorics.PCF

/-!
# Actual labels read by the canonical first-exit graphs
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
/-- Only the canonical finite-screen decoders are used. A label of
an arbitrary graph is not included merely because it is attainable. -/
def orbitGraphLabels (k : Point δ → Cardinal.{u}) (μ : Cardinal.{u})
    (B : Cardinal.{u} → Set (Point δ × ℕ)) (Y₀ : ℕ → Set (Point δ))
    (i : Point δ) (U : Ideal (Point δ)) (V : Point δ → Ideal (Point δ))
    (τ : Cardinal.{u}) (d : ℕ) : Set Cardinal.{u} :=
  {ν | ν ≤ τ ∧ ∃ F : Finset Cardinal.{u}, (∀ γ ∈ F, γ < τ) ∧
    ScheduledGraphValue k μ B Y₀ i U V (screenHeight B F d) ν}

theorem SiteScheduleWitness.screen_top (h : SiteScheduleWitness k μ B Y₀ i τ U V)
    (hY : TracePlateau k μ B (Y₀ 0) d₀)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hB : JechSystem (rowArray k) B) (hd : d₀ ≤ d)
    (F : Finset Cardinal.{u}) :
    (U.fubini V).Eventually fun t => (t,screenHeight B F d t+1) ∈ B τ := by
  obtain ⟨Z,hz⟩ := h.kernel
  have ht : TerminalDefect k μ (U.fubini V) τ :=
    h.returned (fun _ _ => Z) (fun _ _ => hz) (fun _ => 0)
  have hc := h.emission.join h.source.ultra 0
  have he := terminal_generator_large hk hp hB hc.ultra ht.value
  exact (U.fubini V).eventually_mono ((U.fubini V).eventually_and hc.sites he)
    fun t ht' => hB.transitive _ (t,0) ht'.2
      (hY.tail t ht'.1.1 _ (hd.trans (floor_le_screenHeight t)))

end InfinitaryCombinatorics.PCF

/-!
# Every auxiliary generator system recovers the terminal label from the graph menu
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
/-- Change the generator system *after* fixing the graph menu. The resulting
union still carries the terminal value. This is an assertion on the union
of generators, not yet a computation of the spectrum of the labels. -/
theorem SiteScheduleWitness.menu_union (h : SiteScheduleWitness k μ B Y₀ i τ U V)
    (hY : TracePlateau k μ B (Y₀ 0) d₀)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hw : ∀ j, pseudopower (omegaStep (k j)) = Order.succ (omegaStep (k j)))
    (hB : JechSystem (rowArray k) B) (hd : d₀ ≤ d)
    {B' : Cardinal.{u} → Set (Point δ × ℕ)} (hB' : JechSystem (rowArray k) B') :
    OnSupport (rowArray k)
      (B τ ∩ ⋃ ν ∈ orbitGraphLabels k μ B Y₀ i U V τ d, B' ν) τ := by
  classical
  let X := orbitGraphLabels k μ B Y₀ i U V τ d
  let S := B τ ∩ ⋃ ν ∈ X, B' ν
  letI : Nonempty (Point δ × ℕ) := ⟨(i,0)⟩
  obtain ⟨F,hF,hcov⟩ := hB.compact_cover (rowArray_regular hk)
    (rowArray_progressive hk hp) S
  by_contra hn
  have hlo (γ) (hγ : γ ∈ F) : γ < τ := by
    obtain ⟨W,hW,hn',ht⟩ := hF γ hγ
    have hS : W.Eventually (· ∈ S) := (hW.small_or_compl_small (· ∈ S)).resolve_left hn'
    have hle := hB.tcf_le_of_mem hW ht (W.eventually_mono hS fun _ hx => hx.1)
    exact lt_of_le_of_ne hle fun he => hn ((congrArg (OnSupport (rowArray k) S) he).mp (hF γ hγ))
  have hm := h.menu hY hk hp hw hB hlo hd
  obtain ⟨ν,hl,_,hv⟩ := hm.avoid
  have hx : ν ∈ X := ⟨hl,F,hlo,hv⟩
  have hu := (h.emission.join h.source.ultra 0).ultra
  have ha := pairedRow_generator hk hp hB' hu hv.initial
  have he := (U.fubini V).eventually_and hm.clear
    ((U.fubini V).eventually_and (h.screen_top hY hk hp hB hd F) ha)
  apply hu.1.not_eventually_false
  apply (U.fubini V).eventually_mono he
  intro t ht
  have hs : (t,screenHeight B F d t + 1) ∈ S :=
    ⟨ht.2.1,mem_iUnion₂.mpr ⟨ν,hx,ht.2.2⟩⟩
  obtain ⟨γ,hγ,hg⟩ := hcov _ hs
  exact ht.1.2 _ hγ hg

end InfinitaryCombinatorics.PCF

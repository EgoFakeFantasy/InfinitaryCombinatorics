import InfinitaryCombinatorics.PCF.Sh805.StationaryGraphSums

/-!
# Localize a full width of generator limits with one outer law
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {A X L J : Type u} {a : A → Cardinal.{u}} {B : Cardinal.{u} → Set A}
  {κ : Cardinal.{u}} {S : L → Set X} {V : J → X → Ideal A}
  {T : J → Set A} {τ : J → Cardinal.{u}}
/-- A common family and law for all the coordinates, not a separate
compression chosen once a coordinate has been fixed. -/
theorem sized_joint_localization [Nonempty L]
    (hne : ∀ l, (S l).Nonempty) (hd : ∀ l m, ∃ n, S n ⊆ S l ∩ S m)
    (hk : ℵ₀ ≤ κ) (hj : #J ≤ κ) (hT : ∀ j, #(T j) ≤ κ)
    (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, κ < a i)
    (hprog : ∀ i, #A < a i) (hB : JechSystem a B)
    (hu : ∀ j x, (V j x).IsUltrafilterDual)
    (hc : ∀ j x, (V j x).Eventually (· ∈ (T j)))
    (he : ∀ j x, (V j x).Eventually (· ∈ (B (τ j))))
    (hl : ∀ j, ∀ ν < τ j, ∃ l, ∀ x ∈ S l, (V j x).Small (· ∈ (B ν))) (l : L) :
    ∃ (Y : Type u) (f : Y → X) (D : Ideal Y),
      #Y ≤ κ ∧ D.IsUltrafilterDual ∧ (∀ y, f y ∈ S l) ∧
      ∀ j, HasTrueCofinality (frame a (D.fubini fun y => V j (f y))) (length (τ j)) := by
  classical
  choose Y f D hY hD hf ht using fun F : Finset J =>
    finite_joint_localization (F := F) (V := V) (τ := τ) (T := T)
      hne hd hk (fun j _ => hT j) hr hp hprog hB
      (fun j _ => hu j) (fun j _ => hc j) (fun j _ => he j) (fun j _ => hl j) l
  let I := SetIdeal.ofFilter (Filter.atTop : Filter (Finset J))
  have hi : I.IsProper := by
    rw [← SetIdeal.dual_neBot_iff,SetIdeal.dual_ofFilter]
    infer_instance
  obtain ⟨E,hE,hIe⟩ := exists_ultrafilterDual_ideal_extending I hi
  have hm (j : J) : E.Eventually fun F => j ∈ F := by
    apply hIe
    change {F : Finset J | j ∈ F} ∈ SetIdeal.dual I
    rw [show SetIdeal.dual I = Filter.atTop from SetIdeal.dual_ofFilter _,Filter.mem_atTop_sets]
    exact ⟨{j},fun _ h => h (Finset.mem_singleton_self j)⟩
  let Z := Σ F : Finset J, Y F
  let g (z : Z) := f z.1 z.2
  let W (F : Finset J) : Ideal Z := (D F).pushforward (fun y => ⟨F,y⟩)
  have hZ : #Z ≤ κ := by
    have hJ : #(Finset J) ≤ κ := by
      rcases finite_or_infinite J with h|h
      · letI := Fintype.ofFinite J
        exact (lt_aleph0_of_finite _).le.trans hk
      exact (mk_finset_of_infinite J).trans_le hj
    dsimp [Z]
    rw [mk_sigma]
    exact (sum_le_sum _ (fun _ : Finset J => κ) hY).trans
      ((sum_const' _ _).trans_le ((mul_le_mul' hJ le_rfl).trans_eq (mul_eq_self hk)))
  refine ⟨Z,g,E.fubini W,hZ,hE.fubini _ (fun F => (hD F).pushforward _),
    fun z => hf z.1 z.2,?_⟩
  intro j
  exact hB.tcf_sum_of_eventually hr hprog hE
    (V := fun F => (D F).fubini fun y => V j (f F y))
    (fun F => (hD F).fubini _ (fun _ => hu j _))
    (E.eventually_mono (hm j) fun F hjF => ht F j hjF)

end InfinitaryCombinatorics.PCF

/-!
# Reading the individual label products of the common law
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {A X L J : Type u} {a : A → Cardinal.{u}} {B : Cardinal.{u} → Set A}
  {κ : Cardinal.{u}} {S : L → Set X} {V : J → X → Ideal A}
  {T : J → Set A} {τ : J → Cardinal.{u}}
/-- Reverse direction for an existing flattened true cofinality:
the intermediate factor values are read at exactly the same outer law. -/
theorem labels_of_fubini_value {D : Ideal X} {W : X → Ideal A}
    {b : X → Cardinal.{u}} {ν : Cardinal.{u}}
    (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #X < a i)
    (hu : ∀ x, (W x).IsUltrafilterDual)
    (ht : ∀ x, HasTrueCofinality (frame a (W x)) (length (b x)))
    (hD : D.IsUltrafilterDual)
    (hc : HasTrueCofinality (frame a (D.fubini W)) (length ν)) :
    HasTrueCofinality (frame b D) (length ν) := by
  have hb (x) : (b x).IsRegular := by
    obtain ⟨μ,hμ,hm⟩ := ultra_tcf_indexed hr (hu x)
    exact unique_tcf _ hm (ht x) ▸ hμ
  obtain ⟨ρ,_,hρ⟩ := ultra_tcf_indexed hb hD
  exact unique_tcf _ (fubini_tcf hr hp W hu ht hD hρ) hc ▸ hρ

end InfinitaryCombinatorics.PCF

/-!
# Independent refinements of one finite low screen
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
  {Λ : Type u} {H₁ : Λ → Finset Cardinal.{u} → ℕ} {w : Λ → X₀ → Cardinal.{u}}
  {p : Λ → Finset Cardinal.{u} → Finset Cardinal.{u}}
/-- A refinement may depend on the entire common finite list. Only
containment of the union on the actual array is required. -/
structure ScreenProgram (B : Cardinal.{u} → Set (Point δ × ℕ)) (τ : Cardinal.{u})
    (d₀ : ℕ) (p : Finset Cardinal.{u} → Finset Cardinal.{u})
    (H : Finset Cardinal.{u} → ℕ) : Prop where
  low : ∀ F, (∀ γ ∈ F, γ < τ) → ∀ γ ∈ p F, γ < τ
  cover : ∀ F, (∀ γ ∈ F, γ < τ) → screenUnion B F ⊆ screenUnion B (p F)
  threshold : ∀ F, (∀ γ ∈ F, γ < τ) → d₀ ≤ H (p F)

theorem ScreenProgram.constant_row (hd : d₀ ≤ d) :
    ScreenProgram B τ d₀ id (fun _ => d) :=
  ⟨fun _ hf => hf,fun _ _ => Subset.rfl,fun _ _ => hd⟩

noncomputable section

/-- The family of raw laws used before any anchor walk. -/
def programSignal (B : Cardinal.{u} → Set (Point δ × ℕ)) (τ : Cardinal.{u})
    (W : Ideal (Point δ)) (p : Finset Cardinal.{u} → Finset Cardinal.{u})
    (H : Finset Cardinal.{u} → ℕ) (x : ScreenIndex B τ) : Ideal (Point δ × ℕ) :=
  screenSignal B W (p x.labels) (H (p x.labels))

end

end InfinitaryCombinatorics.PCF

/-!
# One compressed law avoids all relevant low generators simultaneously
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
  {Λ : Type u} {H₁ : Λ → Finset Cardinal.{u} → ℕ} {w : Λ → X₀ → Cardinal.{u}}
  {p : Λ → Finset Cardinal.{u} → Finset Cardinal.{u}}
theorem SiteScheduleWitness.joint_cone
    (h : SiteScheduleWitness k μ B Y₀ i τ U V)
    (hY : TracePlateau k μ B (Y₀ 0) d₀)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hw : ∀ j, pseudopower (omegaStep (k j)) = Order.succ (omegaStep (k j)))
    (hB : JechSystem (rowArray k) B)
    (hkκ : ℵ₀ ≤ κ) (hi : #(Iio i) ≤ κ) (hpκ : ∀ z, κ < rowArray k z)
    (hj : #Λ ≤ κ) (hP : ∀ r, ScreenProgram B τ d₀ (p r) (H₁ r))
    (x₀ : ScreenIndex B τ) :
    ∃ (X : Type u) (s : X → ScreenIndex B τ) (L : Ideal X),
      #X ≤ κ ∧ L.IsUltrafilterDual ∧ (∀ x, s x ∈ x₀.cone) ∧
      ∀ r, HasTrueCofinality (frame (rowArray k)
        (L.fubini fun x => programSignal B τ (U.fubini V) (p r) (H₁ r) (s x))) (length τ) := by
  letI : Nonempty (ScreenIndex B τ) := ⟨x₀⟩
  have hu := h.emission.join h.source.ultra 0
  let W (r) := programSignal B τ (U.fubini V) (p r) (H₁ r)
  have hl (r γ) (hγ : γ < τ) : ∃ x : ScreenIndex B τ, ∀ y ∈ x.cone, (W r y).Small (· ∈ (B γ)) := by
    obtain ⟨x,hx⟩ := ScreenIndex.omit (B := B) hγ
    refine ⟨x,fun y hy => ?_⟩
    have hm := h.menu hY hk hp hw hB ((hP r).low _ y.low) ((hP r).threshold _ y.low)
    exact hm.outside hu.ultra ((hx y hy).trans ((hP r).cover _ y.low))
  exact sized_joint_localization (V := W) (S := ScreenIndex.cone)
    (T := fun _ => screenCarrier i) (τ := fun _ => τ)
    (fun x => ⟨x,Subset.rfl⟩) ScreenIndex.directed hkκ hj
    (fun _ => screenCarrier_size hkκ hi) (rowArray_regular hk) hpκ
    (rowArray_progressive hk hp) hB (fun _ _ => screenSignal_ultra hu.ultra)
    (fun r x => screenCarrier_conull hu (screenHeight B (p r x.labels) (H₁ r (p r x.labels))))
    (fun r x => h.screen_top hY hk hp hB ((hP r).threshold _ x.low) _) hl x₀

end InfinitaryCombinatorics.PCF

/-!
# Reading and rescheduling a fixed compressed cone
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
  {Λ : Type u} {H₁ : Λ → Finset Cardinal.{u} → ℕ} {w : Λ → X₀ → Cardinal.{u}}
  {p : Λ → Finset Cardinal.{u} → Finset Cardinal.{u}}
theorem SiteScheduleWitness.screen_reading
    (h : SiteScheduleWitness k μ B Y₀ i τ U V)
    (hY : TracePlateau k μ B (Y₀ 0) d₀)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hw : ∀ j, pseudopower (omegaStep (k j)) = Order.succ (omegaStep (k j)))
    (hB : JechSystem (rowArray k) B)
    (hs : #X₀ ≤ max ℵ₀ #(Iio i)) (hpX : ∀ z, #X₀ < rowArray k z)
    (hL : L₀.IsUltrafilterDual)
    (hl : ∀ x, ∀ γ ∈ G₀ x, γ < τ)
    (hr : ∀ x, screenUnion B F₀ ⊆ screenUnion B (G₀ x))
    (hd : ∀ x, d₀ ≤ H₀ (G₀ x))
    (ht : HasTrueCofinality (frame (rowArray k)
      (L₀.fubini fun x => screenSignal B (U.fubini V) (G₀ x) (H₀ (G₀ x)))) (length τ)) :
    ∃ v : X₀ → Cardinal.{u}, ReturnedHeightFamily k μ B Y₀ i U V τ F₀ H₀ G₀ v L₀ := by
  choose v hv _ ha using fun x => (h.menu hY hk hp hw hB (hl x) (hd x)).avoid
  have hU := (h.emission.join h.source.ultra 0).ultra
  let W (x) := screenSignal B (U.fubini V) (G₀ x) (H₀ (G₀ x))
  have hW (x) : (W x).IsUltrafilterDual := screenSignal_ultra hU
  have ho := labels_of_fubini_value (rowArray_regular hk) hpX hW
    (fun x => (ha x).initial_signal hk hp h.emission h.source.ultra) hL ht
  refine ⟨v,hs,hl,hr,?_,ha,hL,ho,ht,?_⟩
  · intro x
    refine ⟨hv x,?_⟩
    intro hn
    have hg := pairedRow_generator hk hp hB hU (ha x).initial
    have hm := (h.menu hY hk hp hw hB (hl x) (hd x)).outside hU
      (γ := v x) (fun _ hh => hr x ⟨_,hn,hh⟩)
    exact (hW x).not_small_and_compl_small _ ⟨hm,hg⟩
  exact ScheduledGraphValue.stable_sum (G₀ := G₀)
    (d₁ := H₀ ∘ G₀) ha hk hp h.emission h.source.ultra hpX hL ho

/-- The support, membership in the starting cone, and the outer law
are chosen *before* the program parameter, not for each parameter. -/
structure JointScreenFamily (k : Point δ → Cardinal.{u}) (μ : Cardinal.{u})
    (B : Cardinal.{u} → Set (Point δ × ℕ)) (Y₀ : ℕ → Set (Point δ)) (i : Point δ)
    (U : Ideal (Point δ)) (V : Point δ → Ideal (Point δ)) (τ : Cardinal.{u})
    (F₀ : Finset Cardinal.{u})
    (p : Λ → Finset Cardinal.{u} → Finset Cardinal.{u}) (H₁ : Λ → Finset Cardinal.{u} → ℕ)
    (G₀ : X₀ → Finset Cardinal.{u}) (w : Λ → X₀ → Cardinal.{u}) (L₀ : Ideal X₀) : Prop where
  size : #X₀ ≤ max ℵ₀ #(Iio i)
  low : ∀ x, ∀ γ ∈ G₀ x, γ < τ
  refines : ∀ x, screenUnion B F₀ ⊆ screenUnion B (G₀ x)
  ultra : L₀.IsUltrafilterDual
  run : ∀ r, ReturnedHeightFamily k μ B Y₀ i U V τ F₀ (H₁ r) (p r ∘ G₀) (w r) L₀

end InfinitaryCombinatorics.PCF

/-!
# Simultaneously schedule a cut-width family of screen refinements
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
  {Λ : Type u} {H₁ : Λ → Finset Cardinal.{u} → ℕ} {w : Λ → X₀ → Cardinal.{u}}
  {p : Λ → Finset Cardinal.{u} → Finset Cardinal.{u}}
theorem SiteScheduleWitness.common_screens
    (h : SiteScheduleWitness k μ B Y₀ i τ U V)
    (hY : TracePlateau k μ B (Y₀ 0) d₀)
    (hu : ℵ₀ < δ) (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hw : ∀ j, pseudopower (omegaStep (k j)) = Order.succ (omegaStep (k j)))
    (hB : JechSystem (rowArray k) B) (hf : ∀ γ ∈ F₀, γ < τ)
    (hj : #Λ ≤ max ℵ₀ #(Iio i)) (hP : ∀ r, ScreenProgram B τ d₀ (p r) (H₁ r)) :
    ∃ (X : Type u) (G : X → Finset Cardinal.{u}) (v : Λ → X → Cardinal.{u}) (L : Ideal X),
      JointScreenFamily k μ B Y₀ i U V τ F₀ p H₁ G v L := by
  let κ := max ℵ₀ #(Iio i)
  have hκ : κ < δ := max_lt hu ((mk_Iio_lt i (by simp)).trans_eq (mk_ord_toType δ))
  have hpκ (z) : κ < rowArray k z := by
    have hl : #(Point δ) ≤ #(Point δ × ℕ) :=
      mk_le_of_injective (f := fun t => (t,0)) fun _ _ h => congrArg Prod.fst h
    exact (hκ.trans_eq (mk_ord_toType δ).symm).trans_le hl |>.trans (rowArray_progressive hk hp z)
  let x₀ : ScreenIndex B τ := ScreenIndex.ofLabels hf
  obtain ⟨X,s,L,hX,hL,hs,ht⟩ := h.joint_cone hY hk hp hw hB (le_max_left _ _)
    (le_max_right _ _) hpκ hj hP x₀
  let G (x) := (s x).labels
  have hl (x) : ∀ γ ∈ G x, γ < τ := (s x).low
  have hr (x) : screenUnion B F₀ ⊆ screenUnion B (G x) := by
    dsimp [G]
    rw [← (s x).same]
    exact hs x
  choose v hv using fun r => h.screen_reading (G₀ := p r ∘ G) (H₀ := H₁ r)
    hY hk hp hw hB hX (fun z => hX.trans_lt (hpκ z)) hL
    (fun x => (hP r).low _ (hl x)) (fun x => (hr x).trans ((hP r).cover _ (hl x)))
    (fun x => (hP r).threshold _ (hl x)) (ht r)
  exact ⟨X,G,v,L,hX,hl,hr,hL,hv⟩

end InfinitaryCombinatorics.PCF

/-!
# Adaptive choices from finitely many programs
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
  {Λ : Type u} {H₁ : Λ → Finset Cardinal.{u} → ℕ} {w : Λ → X₀ → Cardinal.{u}}
  {p : Λ → Finset Cardinal.{u} → Finset Cardinal.{u}}
/-- After the family and its outer law are fixed, use an arbitrary
finite list of programs and choose between those at each support
index. This does not assume that the law is countably complete. -/
theorem JointScreenFamily.switch
    (h : JointScreenFamily k μ B Y₀ i U V τ F₀ p H₁ G₀ w L₀)
    (hs : SiteScheduleWitness k μ B Y₀ i τ U V)
    (hu : ℵ₀ < δ) (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (e : X₀ → Λ) (R : Finset Λ) (he : L₀.Eventually fun x => e x ∈ R)
    (J : X₀ → Point δ → ℕ → Point δ → Ideal (Point δ))
    (hh : ∀ x j m, UniversalAnchorKernel μ B Y₀ i (J x j m))
    (M : X₀ → Point δ → ℕ) :
    HasTrueCofinality (frame (fun x => w (e x) x) L₀) (length τ) ∧
    HasTrueCofinality (frame (rowArray k) (scheduledScreenSum B U V
      (fun x => p (e x) (G₀ x)) (fun x => H₁ (e x) (p (e x) (G₀ x))) L₀ J M)) (length τ) := by
  obtain ⟨r,_,hr⟩ := h.ultra.exists_eventually_of_finset_cover
    (P := fun r x => r = e x) R (L₀.eventually_mono he fun x hx => ⟨e x,hx,rfl⟩)
  have hU := (hs.emission.join hs.source.ultra 0).ultra
  have hw (z x) : (w z x).IsRegular := by
    let W := screenSignal B (U.fubini V) (p z (G₀ x)) (H₁ z (p z (G₀ x)))
    have hW : W.IsUltrafilterDual := screenSignal_ultra hU
    obtain ⟨ρ,hρ,ht⟩ := ultra_tcf_indexed (rowArray_regular hk) hW
    exact unique_tcf _ ht (((h.run z).value x).initial_signal hk hp hs.emission hs.source.ultra) ▸ hρ
  have ht : τ.IsRegular := by
    obtain ⟨ρ,hρ,ht⟩ := ultra_tcf_indexed (hw r) h.ultra
    exact unique_tcf _ ht (h.run r).outer ▸ hρ
  have ho := tcf_of_eventual_eq (hw r) (fun x => hw (e x) x) h.ultra.1 ht
    (L₀.eventually_mono hr fun x hx => congrArg (fun z => w z x) hx) (h.run r).outer
  have hpX (z) : #X₀ < rowArray k z := by
    have hl : #(Point δ) ≤ #(Point δ × ℕ) :=
      mk_le_of_injective (f := fun t => (t,0)) fun _ _ h => congrArg Prod.fst h
    exact (((h.run r).size_lt hu).trans_eq (mk_ord_toType δ).symm).trans_le hl
      |>.trans (rowArray_progressive hk hp z)
  refine ⟨ho,?_⟩
  exact ScheduledGraphValue.stable_sum (G₀ := fun x => p (e x) (G₀ x))
    (d₁ := fun x => H₁ (e x) (p (e x) (G₀ x))) (fun x => (h.run (e x)).value x)
    hk hp hs.emission hs.source.ultra hpX h.ultra ho J hh M

end InfinitaryCombinatorics.PCF

/-!
# Stationarily many cuts with common outer laws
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
  {Λ : Type u} {H₁ : Λ → Finset Cardinal.{u} → ℕ} {w : Λ → X₀ → Cardinal.{u}}
  {p : Λ → Finset Cardinal.{u} → Finset Cardinal.{u}}
theorem PersistentFloor.joint_screens (h : PersistentFloor k μ B R d₀)
    (hr : ReceiverData k μ C D B P r f)
    (hd : δ.IsRegular) (hu : ℵ₀ < δ) (hk : ∀ j, δ < k j) (hg : StrictMono k)
    (hc : ContinuousBelow k)
    (hw : ∀ j, pseudopower (omegaStep (k j)) = Order.succ (omegaStep (k j)))
    (hRE : R ⊆ E) (hED : E ⊆ D) (hR : IsClub R) (hdm : DominantTrace k μ B E R) :
    ∃ Y₀, FloorPanelStack k μ B R d₀ Y₀ ∧ PcfProject.Stationary {i ∈ R |
      ∃ U τ V, SiteScheduleWitness k μ B Y₀ i τ U V ∧
        ∀ F : Finset Cardinal.{u}, (∀ γ ∈ F, γ < τ) →
        ∀ Λ : Type u, #Λ ≤ max ℵ₀ #(Iio i) →
        ∀ p : Λ → Finset Cardinal.{u} → Finset Cardinal.{u},
        ∀ H : Λ → Finset Cardinal.{u} → ℕ, (∀ z, ScreenProgram B τ d₀ (p z) (H z)) →
        ∃ (X : Type u) (G : X → Finset Cardinal.{u}) (v : Λ → X → Cardinal.{u}) (L : Ideal X),
          JointScreenFamily k μ B Y₀ i U V τ F p H G v L} := by
  obtain ⟨Y,hY,hs⟩ := h.schedules hr hd hu hk hg hc hw hRE hED hR hdm
  refine ⟨Y,hY,stationary_mono ?_ hs⟩
  rintro i ⟨hi,U,τ,V,hv⟩
  exact ⟨hi,U,τ,V,hv,fun _ hf _ hj _ _ hm => hv.common_screens (hY.plateau 0) hu
    (fun j => (hu.trans (hk j)).le) (fun j => (mk_ord_toType δ).trans_lt (hk j))
    hw hr.system hf hj hm⟩

end InfinitaryCombinatorics.PCF

import InfinitaryCombinatorics.PCF.Sh805.ThreeScaleCuts

/-!
# Split transport on the real endpoint profiles
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

open OrdinalProduct
variable {I X : Type u} {J : Ideal I} {D : I → Ideal X} {E : Set I} {π : X → I}
  {a : I → Cardinal.{u}} {b : X → Cardinal.{u}}
  {s : ∀ i, Point (a i) → Section b} {τ ν χ : Cardinal.{u}}
  {f : Point τ → Section a} {α : Point τ} {z : Section a} {g : X → Ordinal.{u}}
  {L : Ideal X} {p : Point τ → Section b} {ρ : Cardinal.{u}}

/-- The new family of scales here is only a comparison of the two
actual cofinality products. The cut witnesses themselves have not
been replaced. -/
theorem SplitCutReadings.order (h : SplitCutReadings J D s f p α z g χ ν)
    (w : SplitLaw J D E π) :
    ∃ Φ, SplitOrder J (J.fubini D) (endpointCofs (sectionOrd z)) (endpointCofs g) Φ := by
  let M := {i ∈ E | PersistentCut (D i) (s i) (z i) g (endpointCofs (sectionOrd z) i)}
  have v : SplitLaw J D M π := ⟨w.proper,J.eventually_and w.large h.inner,
    fun i hi => w.inner i hi.1,fun i hi => w.cells i hi.1⟩
  exact v.order (endpointCofs_regular _) (endpointCofs_regular _)
    (fun i hi => (hi.2 _ (v.inner i hi) (fun _ ha => ha)).2)

/-- Both sides read the cofinality of the given cut after any two
proper extensions. No disintegration requirement on the second law. -/
theorem SplitCutReadings.extensions (h : SplitCutReadings J D s f p α z g χ ν)
    {U : Ideal I} {V : Ideal X}
    (hu : U.IsProper) (he : J.Le U) (hv : V.IsProper) (hl : (J.fubini D).Le V) :
    HasTrueCofinality (frame (endpointCofs (sectionOrd z)) U) (length ν) ∧
    HasTrueCofinality (frame (endpointCofs g) V) (length ν) :=
  ⟨(h.outer U hu he).2,(h.ambient V hv hl).2⟩

end InfinitaryCombinatorics.PCF

/-!
# Stationary prescribed landings with all three true cofinality products
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν ρ σ : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i t : Point δ} {C S : Set (Point δ)} {K U : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {a d : ℕ}
  {e : ℕ → Point δ} {c : ℕ → Cardinal.{u}} {L : Ideal (ULift.{u} ℕ)}
  {V : ULift.{u} ℕ → Ideal (Point δ)}
  {f : ℕ → Point δ} {b : ℕ → Cardinal.{u}} {m n R : ℕ}
  {x : Point δ → ℕ → Point δ} {q : Point δ → Point δ}
  {v : Point δ → ℕ → Point δ → Cardinal.{u}} {H : Point δ → Point δ → ℕ}
  {h : Point δ → ℕ}
  {M : Point δ → ℕ}
  {g : Point δ → ℕ}
  {P : Ideal (Point δ × ℕ)}
  {y : ℕ → Point δ → Cardinal.{u}} {A : Point δ → ℕ}
  {V' : Ideal (Point δ × ℕ)}
  {Z : Point δ → ℕ → Point δ → Ordinal.{u}}
  {D : Point δ → Cardinal.{u}} {B : Point δ → ℕ → Cardinal.{u}}
  {R' : ℕ} {T : Set (Point δ)}
  {s : ∀ j, Point (D j) → Section (fun l => finStep (k l) (a+n+1))}
  {Y : Point τ → Section D}
  {F : Point τ → Section (fun l => finStep (k l) (a+n+1))}

theorem OrderedCutSpine.profiled_landing (w : OrderedCutSpine k μ S i a R e x q B)
    (h : CutRowData k μ G C) (hi : Order.IsSuccLimit i)
    (he : ((Ideal.finiteSet ℕ).pushforward e).Le K)
    (p : SplitRowLength k i a n e x q B K D τ)
    (hs : ∀ j ∈ range e, RowScale (innerCutLaw x j) (s j))
    (hY : RowScale K Y) (hF : RowScale (K.fubini (innerCutLaw x)) F)
    (hv : ν.IsRegular) (hg : k i < ν) (hl : ν < τ) :
    PcfProject.Stationary {α : Point τ | Order.cof (Iio α) = ν ∧
      ∃ (g : Point δ → Ordinal.{u}) (z : Section D),
      SplitCutReadings K (innerCutLaw x) s Y F α z g (k i) ν ∧
      SplitBoundary K (innerCutLaw x) s z g ∧
      ScaleCut (K.fubini (innerCutLaw x)) (flattenScale q s Y) α g} := by
  have hw : SplitScales K (innerCutLaw x) (range e) q s := ⟨p.law,hs⟩
  refine PcfProject.stationary_mono ?_ (w.landing h hi he p hs hY hF hv hg hl)
  rintro α ⟨hα,g,z,hf,hc,ht,hb,ho,hx⟩
  exact ⟨hα,g,z,hw.profiled hY hF (h.uncountable.trans (h.large i)) hv hα hf ho hx ht,hb,hc⟩

end InfinitaryCombinatorics.PCF

/-!
# A uniform first-block exclusion for every finite set of flattened rows
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν ρ σ : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i t : Point δ} {C S : Set (Point δ)} {K U : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {a d : ℕ}
  {e : ℕ → Point δ} {c : ℕ → Cardinal.{u}} {L : Ideal (ULift.{u} ℕ)}
  {V : ULift.{u} ℕ → Ideal (Point δ)}
  {f : ℕ → Point δ} {b : ℕ → Cardinal.{u}} {m n R : ℕ}
  {x : Point δ → ℕ → Point δ} {q : Point δ → Point δ}
  {v : Point δ → ℕ → Point δ → Cardinal.{u}} {H : Point δ → Point δ → ℕ}
  {h : Point δ → ℕ}
  {M : Point δ → ℕ}
  {g : Point δ → ℕ}
  {P : Ideal (Point δ × ℕ)}
  {y : ℕ → Point δ → Cardinal.{u}} {A : Point δ → ℕ}
  {V' : Ideal (Point δ × ℕ)}
  {Z : Point δ → ℕ → Point δ → Ordinal.{u}}
  {D : Point δ → Cardinal.{u}} {B : Point δ → ℕ → Cardinal.{u}}
  {R' : ℕ} {T : Set (Point δ)}
  {s : ∀ j, Point (D j) → Section (fun l => finStep (k l) (a+n+1))}
  {Y : Point τ → Section D}
  {F : Point τ → Section (fun l => finStep (k l) (a+n+1))}
  {α : Point τ} {z : Section D} {g' : Point δ → Ordinal.{u}} {r l : ℕ}

/-- The number R' depends on the actual law but precedes all scales,
cuts and requested first-block indices. It does not use a choice of
extensions of the law. -/
def EarlyFlatOmission (k : Point δ → Cardinal.{u}) (i : Point δ)
    (U : Ideal (Point δ)) (a R' : ℕ) : Prop :=
  ∀ r ≥ R', ∀ l ≤ a, ¬HasTrueCofinality
    (frame (fun j => finStep (k j) (l+1)) U) (length (finStep (k i) (r+1)))

theorem early_flat_omission (k : Point δ → Cardinal.{u}) (i : Point δ)
    (U : Ideal (Point δ)) (a : ℕ) : ∃ R', EarlyFlatOmission k i U a R' := by
  classical
  let P (l r : ℕ) := HasTrueCofinality
    (frame (fun j => finStep (k j) (l+1)) U) (length (finStep (k i) (r+1)))
  have step (l : ℕ) : ∃ t : ℕ, ∀ r ≥ t, ¬P l r := by
    by_cases h : ∃ r, P l r
    · obtain ⟨r,hr⟩ := h
      exact ⟨r+1,fun s hs h' => ((finStep_strictMono (k i))
        (Nat.succ_lt_succ (show r < s from hs))).ne (unique_tcf _ hr h')⟩
    exact ⟨0,fun r _ h' => h ⟨r,h'⟩⟩
  choose t ht using step
  refine ⟨(Finset.range (a+1)).sup t,fun r hr l hl =>
    ht l r ((Finset.le_sup (f := t) (Finset.mem_range.mpr (Nat.lt_succ_of_le hl))).trans hr)⟩

end InfinitaryCombinatorics.PCF

/-!
# A non-low inner endpoint forces an actual earlier original row on the inner law
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν ρ σ : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i t : Point δ} {C S : Set (Point δ)} {K U : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {a d : ℕ}
  {e : ℕ → Point δ} {c : ℕ → Cardinal.{u}} {L : Ideal (ULift.{u} ℕ)}
  {V : ULift.{u} ℕ → Ideal (Point δ)}
  {f : ℕ → Point δ} {b : ℕ → Cardinal.{u}} {m n R : ℕ}
  {x : Point δ → ℕ → Point δ} {q : Point δ → Point δ}
  {v : Point δ → ℕ → Point δ → Cardinal.{u}} {H : Point δ → Point δ → ℕ}
  {h : Point δ → ℕ}
  {M : Point δ → ℕ}
  {g : Point δ → ℕ}
  {P : Ideal (Point δ × ℕ)}
  {y : ℕ → Point δ → Cardinal.{u}} {A : Point δ → ℕ}
  {V' : Ideal (Point δ × ℕ)}
  {Z : Point δ → ℕ → Point δ → Ordinal.{u}}
  {D : Point δ → Cardinal.{u}} {B : Point δ → ℕ → Cardinal.{u}}
  {R' : ℕ} {T : Set (Point δ)}
  {s : ∀ j, Point (D j) → Section (fun l => finStep (k l) (a+n+1))}
  {Y : Point τ → Section D}
  {F : Point τ → Section (fun l => finStep (k l) (a+n+1))}
  {α : Point τ} {z : Section D} {g' : Point δ → Ordinal.{u}} {r l : ℕ}

theorem SimultaneousFirstBlock.earlier_true
    (p : SimultaneousFirstBlock k μ S i t a R e c b)
    (hk : ∀ j, ℵ₀ ≤ k j)
    {u : Point τ → Section (fun j => finStep (k j) (n+1))}
    (hs : RowScale ((Ideal.finiteSet ℕ).pushforward e) u)
    (hv : ν.IsRegular) (hz : Order.cof (Iio α) = ν)
    (hc : ScaleCut ((Ideal.finiteSet ℕ).pushforward e) u α g')
    (hn : ¬ ((Ideal.finiteSet ℕ).pushforward e).Eventually fun j => (g' j).cof < k j) :
    ∃ m ∈ Finset.range n, HasTrueCofinality
      (frame (fun j => finStep (k j) (m+1)) ((Ideal.finiteSet ℕ).pushforward e)) (length ν) := by
  by_contra! ho
  apply hn
  apply p.screen.low_of_omitted hk p.singular (fun _ ha => ha) hv _ hs hz hc
  intro m hm he
  apply ho m (Finset.mem_range.mpr hm)
  rw [← he]
  exact p.screen.actual m

end InfinitaryCombinatorics.PCF

/-!
# Reflect an endpoint obstruction to one earlier row of the unextended flattened product
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν ρ σ : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i t : Point δ} {C S : Set (Point δ)} {K U : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {a d : ℕ}
  {e : ℕ → Point δ} {c : ℕ → Cardinal.{u}} {L : Ideal (ULift.{u} ℕ)}
  {V : ULift.{u} ℕ → Ideal (Point δ)}
  {f : ℕ → Point δ} {b : ℕ → Cardinal.{u}} {m n R : ℕ}
  {x : Point δ → ℕ → Point δ} {q : Point δ → Point δ}
  {v : Point δ → ℕ → Point δ → Cardinal.{u}} {H : Point δ → Point δ → ℕ}
  {h : Point δ → ℕ}
  {M : Point δ → ℕ}
  {g : Point δ → ℕ}
  {P : Ideal (Point δ × ℕ)}
  {y : ℕ → Point δ → Cardinal.{u}} {A : Point δ → ℕ}
  {V' : Ideal (Point δ × ℕ)}
  {Z : Point δ → ℕ → Point δ → Ordinal.{u}}
  {D : Point δ → Cardinal.{u}} {B : Point δ → ℕ → Cardinal.{u}}
  {R' : ℕ} {T : Set (Point δ)}
  {s : ∀ j, Point (D j) → Section (fun l => finStep (k l) (a+n+1))}
  {Y : Point τ → Section D}
  {F : Point τ → Section (fun l => finStep (k l) (a+n+1))}
  {α : Point τ} {z : Section D} {g' : Point δ → Ordinal.{u}} {r l : ℕ}

theorem OrderedCutSpine.earlier_read (w : OrderedCutSpine k μ S i a R e x q B)
    (ha : ∀ j, ℵ₀ ≤ k j) (hk : K.IsUltrafilterDual)
    (hp : SplitLaw K (innerCutLaw x) (range e) q)
    (hs : ∀ j ∈ range e, RowScale (innerCutLaw x j) (s j))
    (h : SplitCutReadings K (innerCutLaw x) s Y F α z g' (k i) ν)
    (hn : ¬ (K.fubini (innerCutLaw x)).Eventually fun j => (g' j).cof < k j) :
    ∃ m < a+n,
      (K.Eventually fun j => HasTrueCofinality
        (frame (fun l => finStep (k l) (m+1)) (innerCutLaw x j))
        (length (endpointCofs (sectionOrd z) j))) ∧
      HasTrueCofinality (frame (fun l => finStep (k l) (m+1)) (K.fubini (innerCutLaw x)))
        (length ν) := by
  let P (m : ℕ) (j : Point δ) := HasTrueCofinality
    (frame (fun l => finStep (k l) (m+1)) (innerCutLaw x j))
    (length (endpointCofs (sectionOrd z) j))
  have hfail := (hk.eventually_or_eventually_not
    (fun j => (innerCutLaw x j).Eventually fun l => (g' l).cof < k l)).resolve_left hn
  have hw : K.Eventually fun j => ∃ m ∈ Finset.range (a+n), P m j := by
    apply K.eventually_mono (K.eventually_and hp.large (K.eventually_and hfail
      (K.eventually_and h.actual h.inner)))
    intro j hj
    obtain ⟨t,b,p⟩ := w.layers j hj.1
    exact p.earlier_true ha (hs j hj.1) (endpointCofs_regular _ j)
      ((sectionOrd_cof z j).symm.trans hj.2.2.1.1.symm)
      (hj.2.2.2 _ (hp.inner j hj.1) (fun _ ht => ht)).1 hj.2.1
  obtain ⟨m,hm,ht⟩ := hk.exists_eventually_of_finset_cover (P := P) (Finset.range (a+n)) hw
  refine ⟨m,Finset.mem_range.mp hm,ht,?_⟩
  have law : SplitLaw K (innerCutLaw x) {j ∈ range e | P m j} q :=
    ⟨hp.proper,K.eventually_and hp.large ht,
      fun j hj => hp.inner j hj.1,fun j hj => hp.cells j hj.1⟩
  have hr l := finStep_regular (ha l) m
  obtain ⟨Φ,hΦ⟩ := law.order (endpointCofs_regular (sectionOrd z)) hr (fun _ hj => hj.2)
  exact (hΦ.tcf hp.proper hp.proper_flat (endpointCofs_regular _) hr).mp
    (h.outer K hp.proper (fun _ hc => hc)).2

end InfinitaryCombinatorics.PCF

/-!
# Genuine reverse ordering on the same marginal law for every outer late row
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν ρ σ : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i t : Point δ} {C S : Set (Point δ)} {K U : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {a d : ℕ}
  {e : ℕ → Point δ} {c : ℕ → Cardinal.{u}} {L : Ideal (ULift.{u} ℕ)}
  {V : ULift.{u} ℕ → Ideal (Point δ)}
  {f : ℕ → Point δ} {b : ℕ → Cardinal.{u}} {m n R : ℕ}
  {x : Point δ → ℕ → Point δ} {q : Point δ → Point δ}
  {v : Point δ → ℕ → Point δ → Cardinal.{u}} {H : Point δ → Point δ → ℕ}
  {h : Point δ → ℕ}
  {M : Point δ → ℕ}
  {g : Point δ → ℕ}
  {P : Ideal (Point δ × ℕ)}
  {y : ℕ → Point δ → Cardinal.{u}} {A : Point δ → ℕ}
  {V' : Ideal (Point δ × ℕ)}
  {Z : Point δ → ℕ → Point δ → Ordinal.{u}}
  {D : Point δ → Cardinal.{u}} {B : Point δ → ℕ → Cardinal.{u}}
  {R' : ℕ} {T : Set (Point δ)}
  {s : ∀ j, Point (D j) → Section (fun l => finStep (k l) (a+n+1))}
  {Y : Point τ → Section D}
  {F : Point τ → Section (fun l => finStep (k l) (a+n+1))}
  {α : Point τ} {z : Section D} {g' : Point δ → Ordinal.{u}} {r l : ℕ}

/-- The normalizations off the large set have no effect on the
strict comparison. Coordinates are ordered one way; true cofinalities
are strictly ordered the other way. -/
structure OuterRowReversal (k : Point δ → Cardinal.{u}) (K : Ideal (Point δ))
    (d : ℕ) (c : ℕ → Cardinal.{u}) (A : Point δ → Cardinal.{u})
    (ν : Cardinal.{u}) : Prop where
  large : K.Eventually fun j => horizontalRow k 0 j < A j
  top : HasTrueCofinality (frame A K) (length ν)
  reverse : ∀ l, (K.Eventually fun j => horizontalRow k (aboveSlot d l j) j < A j) ∧
    HasTrueCofinality (frame (fun j => horizontalRow k (aboveSlot d l j) j) K)
      (length (c l)) ∧ ν < c l

theorem FirstGapLadder.reverse_all (p : FirstGapLadder k μ T i t d e c)
    (ha : ∀ j, ℵ₀ ≤ k j) (hk : K.IsProper)
    (he : ((Ideal.finiteSet ℕ).pushforward e).Le K)
    {A : Point δ → Cardinal.{u}} (hA : K.Eventually fun j => horizontalRow k 0 j < A j)
    (hν : ν < omegaStep (k i))
    (ht : HasTrueCofinality (frame A K) (length ν)) :
    OuterRowReversal k K d c A ν := by
  refine ⟨hA,ht,fun l => ⟨?_,p.toStationRowLadder.slot_extension ha hk he l,?_⟩⟩
  · cases l with
    | zero => exact hA
    | succ l =>
      exact K.eventually_mono hA fun j hj =>
        ((finStep_lt_omegaStep (k j) (d+l+1)).trans (Order.lt_succ _)).trans hj
  cases l with
  | zero => exact hν.trans ((lt_omegaStep _).trans p.higher)
  | succ l => exact hν.trans ((lt_finStep_succ _ _).trans_le (p.late l).1)

theorem SimultaneousFirstBlock.above_terminal
    (p : SimultaneousFirstBlock k μ S i t a R e c b) (hm : 0 < m) :
    horizontalRow k 0 i < c (m+1) := by
  have h1 : horizontalRow k 0 i = finStep (omegaStep (k i)) (0+1) := rfl
  rw [h1]
  exact ((finStep_strictMono _) (show 0+1 < a+m+1 by omega)).trans_le (p.late m).1

end InfinitaryCombinatorics.PCF

/-!
# Prescribed cuts: either strictly low or aliased to an actual earlier late row
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν ρ σ : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i t : Point δ} {C S : Set (Point δ)} {K U : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {a d : ℕ}
  {e : ℕ → Point δ} {c : ℕ → Cardinal.{u}} {L : Ideal (ULift.{u} ℕ)}
  {V : ULift.{u} ℕ → Ideal (Point δ)}
  {f : ℕ → Point δ} {b : ℕ → Cardinal.{u}} {m n R : ℕ}
  {x : Point δ → ℕ → Point δ} {q : Point δ → Point δ}
  {v : Point δ → ℕ → Point δ → Cardinal.{u}} {H : Point δ → Point δ → ℕ}
  {h : Point δ → ℕ}
  {M : Point δ → ℕ}
  {g : Point δ → ℕ}
  {P : Ideal (Point δ × ℕ)}
  {y : ℕ → Point δ → Cardinal.{u}} {A : Point δ → ℕ}
  {V' : Ideal (Point δ × ℕ)}
  {Z : Point δ → ℕ → Point δ → Ordinal.{u}}
  {D : Point δ → Cardinal.{u}} {B : Point δ → ℕ → Cardinal.{u}}
  {R' : ℕ} {T : Set (Point δ)}
  {s : ∀ j, Point (D j) → Section (fun l => finStep (k l) (a+n+1))}
  {Y : Point τ → Section D}
  {F : Point τ → Section (fun l => finStep (k l) (a+n+1))}
  {α : Point τ} {z : Section D} {g' : Point δ → Ordinal.{u}} {r l : ℕ}

/-- The alias uses the same inner law at every retained owner and the
original flattened law, not a selected extension of the latter. -/
structure EarlierRowAlias (k : Point δ → Cardinal.{u}) (K : Ideal (Point δ))
    (x : Point δ → ℕ → Point δ) (B : Point δ → ℕ → Cardinal.{u})
    (a n r d : ℕ) (c : ℕ → Cardinal.{u}) (i : Point δ)
    (A : Point δ → Cardinal.{u}) : Prop where
  shift : ∃ m, 0 < m ∧ m < n ∧ a+m ≤ r ∧
    (K.Eventually fun j => A j = B j (m+1) ∧ HasTrueCofinality
      (frame (fun l => finStep (k l) (a+m+1)) (innerCutLaw x j)) (length (A j))) ∧
    HasTrueCofinality (frame (fun l => finStep (k l) (a+m+1)) (K.fubini (innerCutLaw x)))
      (length (finStep (k i) (r+1)))
  reversal : OuterRowReversal k K d c A (finStep (k i) (r+1))

theorem OrderedCutSpine.low_or_alias (w : OrderedCutSpine k μ S i a R e x q B)
    (o : FirstGapLadder k μ T i t d e c)
    (h : CutRowData k μ G C) (hS : S ⊆ C)
    (hk : K.IsUltrafilterDual) (he : ((Ideal.finiteSet ℕ).pushforward e).Le K)
    (ho : EarlyFlatOmission k i (K.fubini (innerCutLaw x)) a R') (hr : R' ≤ r)
    (hs : ∀ j ∈ range e, RowScale (innerCutLaw x j) (s j))
    (p : SplitCutReadings K (innerCutLaw x) s Y F α z g' (k i) (finStep (k i) (r+1))) :
    ((K.fubini (innerCutLaw x)).Eventually fun l => (g' l).cof < k l) ∨
      EarlierRowAlias k K x B a n r d c i (endpointCofs (sectionOrd z)) := by
  by_cases hn : (K.fubini (innerCutLaw x)).Eventually fun l => (g' l).cof < k l
  · exact Or.inl hn
  have hw := w.split hk.1 he
  obtain ⟨l,hl,ht,hf⟩ := w.earlier_read h.aleph hk hw hs p hn
  have hal : a < l := lt_of_not_ge (fun hla => ho r hr l hla hf)
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hal.le
  have hm : 0 < m := by omega
  have hb := w.flat_bound h hS hk.1 he hf
  have hmr := (finStep_strictMono _).le_iff_le.mp hb
  have ha : K.Eventually fun j => endpointCofs (sectionOrd z) j = B j (m+1) ∧
      horizontalRow k 0 j < endpointCofs (sectionOrd z) j := by
    apply K.eventually_mono (K.eventually_and hw.large ht)
    intro j hj
    obtain ⟨u,b,hp⟩ := w.layers j hj.1
    have h' : HasTrueCofinality
        (frame (fun l => finStep (k l) (a+m+1)) (innerCutLaw x j))
        (length (B j (m+1))) := hp.actual (m+1)
    have eq := unique_tcf _ hj.2 h'
    exact ⟨eq,(hp.above_terminal hm).trans_eq eq.symm⟩
  refine Or.inr ⟨⟨m,hm,by omega,by omega,?_,hf⟩,
    o.reverse_all h.aleph hk.1 he (K.eventually_mono ha fun _ h => h.2)
      (finStep_lt_omegaStep _ _) (p.outer K hk.1 (fun _ h => h)).2⟩
  exact K.eventually_mono (K.eventually_and ha ht) fun _ h => ⟨h.1.1,h.2⟩

end InfinitaryCombinatorics.PCF

/-!
# Every stationary three-scale landing at a sufficiently late first-block index
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν ρ σ : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i t : Point δ} {C S : Set (Point δ)} {K U : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {a d : ℕ}
  {e : ℕ → Point δ} {c : ℕ → Cardinal.{u}} {L : Ideal (ULift.{u} ℕ)}
  {V : ULift.{u} ℕ → Ideal (Point δ)}
  {f : ℕ → Point δ} {b : ℕ → Cardinal.{u}} {m n R : ℕ}
  {x : Point δ → ℕ → Point δ} {q : Point δ → Point δ}
  {v : Point δ → ℕ → Point δ → Cardinal.{u}} {H : Point δ → Point δ → ℕ}
  {h : Point δ → ℕ}
  {M : Point δ → ℕ}
  {g : Point δ → ℕ}
  {P : Ideal (Point δ × ℕ)}
  {y : ℕ → Point δ → Cardinal.{u}} {A : Point δ → ℕ}
  {V' : Ideal (Point δ × ℕ)}
  {Z : Point δ → ℕ → Point δ → Ordinal.{u}}
  {D : Point δ → Cardinal.{u}} {B : Point δ → ℕ → Cardinal.{u}}
  {R' : ℕ} {T : Set (Point δ)}
  {s : ∀ j, Point (D j) → Section (fun l => finStep (k l) (a+n+1))}
  {Y : Point τ → Section D}
  {F : Point τ → Section (fun l => finStep (k l) (a+n+1))}
  {α : Point τ} {z : Section D} {g' : Point δ → Ordinal.{u}} {r l : ℕ}

/-- The omitted small rows are fixed before all ambient positive rows
and all three input scales. We need not assume r < a+n: any first-block
index below the true length works. -/
theorem OrderedCutSpine.stationary_low_or_alias
    (w : OrderedCutSpine k μ S i a R e x q B)
    (o : FirstGapLadder k μ T i t d e c)
    (h : CutRowData k μ G C) (hS : S ⊆ C) (hi : Order.IsSuccLimit i)
    (hk : K.IsUltrafilterDual) (he : ((Ideal.finiteSet ℕ).pushforward e).Le K) :
    ∃ R', ∀ r ≥ R', ∀ n D τ, SplitRowLength k i a n e x q B K D τ →
      ∀ (s : ∀ j, Point (D j) → Section (fun l => finStep (k l) (a+n+1)))
        (Y : Point τ → Section D) (F : Point τ → Section (fun l => finStep (k l) (a+n+1))),
      (∀ j ∈ range e, RowScale (innerCutLaw x j) (s j)) →
      RowScale K Y → RowScale (K.fubini (innerCutLaw x)) F →
      finStep (k i) (r+1) < τ →
      PcfProject.Stationary {α : Point τ | ∃ (g : Point δ → Ordinal.{u}) (z : Section D),
        SplitCutReadings K (innerCutLaw x) s Y F α z g (k i) (finStep (k i) (r+1)) ∧
        SplitBoundary K (innerCutLaw x) s z g ∧
        ScaleCut (K.fubini (innerCutLaw x)) (flattenScale q s Y) α g ∧
        (((K.fubini (innerCutLaw x)).Eventually fun l => (g l).cof < k l) ∨
          EarlierRowAlias k K x B a n r d c i (endpointCofs (sectionOrd z)))} := by
  obtain ⟨R',ho⟩ := early_flat_omission k i (K.fubini (innerCutLaw x)) a
  refine ⟨R',?_⟩
  intro r hr n D τ p s Y F hs hY hF hl
  refine PcfProject.stationary_mono ?_ (w.profiled_landing h hi he p hs hY hF
    (finStep_regular (h.aleph i) r) (lt_finStep_succ _ _) hl)
  rintro α ⟨_,g,z,hc,hb,hf⟩
  exact ⟨g,z,hc,hb,hf,w.low_or_alias o h hS hk he ho hr hs hc⟩

end InfinitaryCombinatorics.PCF

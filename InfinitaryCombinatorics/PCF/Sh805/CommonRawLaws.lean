import InfinitaryCombinatorics.PCF.Sh805.MenuGeneratorUnion
import InfinitaryCombinatorics.PCF.Sh805.PeakMeshExtension

/-!
# A common raw carrier and a pointwise height on the original sites
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν κ : Cardinal.{u}} {k b : Point δ → Cardinal.{u}}
  {i j : Point δ} {E Q T S C : Set (Point δ)} {U : Ideal (Point δ)}
  {V : Point δ → Ideal (Point δ)} {G : Cardinal.{u} → Set (Point δ × ℕ)}
  {n m : ℕ} {D : Set (Iio i)} {I : Type u} {K : Ideal I} {e : I → Point δ} {v : I → ℕ}
  {F : Cardinal.{u} → Cardinal.{u}}
  {A H : Set (Point δ)} {g : Point δ → Point δ} {w : Point κ → Point δ}
  {d : ℕ} {X Y : Set (Point δ)} {l : Point δ} {r : I → Point δ × ℕ}
  {P R : Finset Cardinal.{u}} {x : Point δ} {z : Point δ → ℕ}
/-- The anchor, not a choice of particular tail law, forces all
later relays to carry the same Y. The height is allowed to vary
with the raw input l. -/
structure RawRowCarrier (k : Point δ → Cardinal.{u})
    (G : Cardinal.{u} → Set (Point δ × ℕ)) (Q : Set (Point δ))
    (P : Finset Cardinal.{u}) (x : Point δ) (Y : Set (Point δ))
    (z : Point δ → ℕ) : Prop where
  anchor : x ∈ Y
  sites : ∀ l, l ∈ Y ↔ l ∈ Q ∧ ∀ γ ∈ P, (l,0) ∉ G γ
  rows : ∀ l ∈ Y, ∀ n : ℕ, n = 0 ∨ z l < n →
    (l,n) ∈ G (horizontalRow k 0 l) ∧ ∀ γ ∈ P, (l,n) ∉ G γ

theorem CutRowData.carrier (h : CutRowData k μ G C)
    (hx : x ∈ Q) (hp : ∀ γ ∈ P, (x,0) ∉ G γ) :
    ∃ Y z, RawRowCarrier k G Q P x Y z := by
  classical
  let A := fun l => ∀ γ ∈ P, (l,0) ∉ G γ
  let Y := {l ∈ Q | A l}
  have aux (l : Point δ) : ∃ d : ℕ, A l → ∀ m ≥ d,
      (l,m+1) ∈ G (horizontalRow k 0 l) ∧ ∀ γ ∈ P, (l,m+1) ∉ G γ := by
    by_cases hl : A l
    · obtain ⟨a,ha⟩ := missing_screen_tail h.aleph h.vertical h.system hl 0
      obtain ⟨u,hu⟩ := omegaStep_tail (h.aleph l) (rowArray_regular h.aleph)
        (rowArray_progressive h.aleph h.size) (h.vertical l)
        (r := fun n => (l,n+1)) (fun _ => rfl) (h.system.generates _)
      exact ⟨max a u,fun _ m hm => ⟨hu m ((le_max_right _ _).trans hm),
        (ha m ((le_max_left _ _).trans hm)).2⟩⟩
    exact ⟨0,fun hn => (hl hn).elim⟩
  choose z hz using aux
  refine ⟨Y,z,⟨hx,hp⟩,fun _ => Iff.rfl,?_⟩
  rintro l hl (_|m) hn
  · exact ⟨(h.system.generates _).fiber (rowArray_regular h.aleph)
      (rowArray_progressive h.aleph h.size) rfl,hl.2⟩
  exact hz l hl.2 m (Nat.le_of_lt_succ (hn.resolve_left (Nat.succ_ne_zero _)))

end InfinitaryCombinatorics.PCF

/-!
# Add the entire finite cut test to any prescribed finite lower screen
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν κ : Cardinal.{u}} {k b : Point δ → Cardinal.{u}}
  {i j : Point δ} {E Q T S C : Set (Point δ)} {U : Ideal (Point δ)}
  {V : Point δ → Ideal (Point δ)} {G : Cardinal.{u} → Set (Point δ × ℕ)}
  {n m : ℕ} {D : Set (Iio i)} {I : Type u} {K : Ideal I} {e : I → Point δ} {v : I → ℕ}
  {F : Cardinal.{u} → Cardinal.{u}}
  {A H : Set (Point δ)} {g : Point δ → Point δ} {w : Point κ → Point δ}
  {d : ℕ} {X Y : Set (Point δ)} {l : Point δ} {r : I → Point δ × ℕ}
  {P R : Finset Cardinal.{u}} {x : Point δ} {z : Point δ → ℕ}
/-- Includes the countable-cofinality case. No regularity or membership
of the user-supplied lower labels in the spectrum is required. -/
theorem CutRowData.common_test (h : CutRowData k μ G C)
    (hU : CutLaw Q i U) (ht : HasTrueCofinality (frame (horizontalRow k 0) U) (length τ))
    (hh : horizontalRow k 0 i < τ) (hr : ∀ γ ∈ R, γ < τ) :
    ∃ (P : Finset Cardinal.{u}) (x : Point δ) (Y : Set (Point δ)) (z : Point δ → ℕ),
      R ⊆ P ∧ (∀ γ ∈ P, γ < τ) ∧
      (∀ n, ∃ γ ∈ P, G (horizontalRow k n i) ⊆ G γ) ∧
      x < i ∧ RawRowCarrier k G Q P x Y z := by
  classical
  obtain ⟨L,hle,hL⟩ := h.cut_test i
  let P := R ∪ L
  have hv : ∀ γ ∈ P, γ < τ := by
    intro γ hγ
    exact (Finset.mem_union.mp hγ).elim (hr γ) (fun hl => (hle γ hl).trans_lt hh)
  have hm : U.Eventually fun l => ∀ γ ∈ P, (l,0) ∉ G γ := by
    refine finite_site_tests (P₁ := fun γ l => (l,0) ∉ G γ) ?_
    intro γ hγ
    exact (hU.ultra.eventually_or_eventually_not _).resolve_left fun hd =>
      (hv γ hγ).not_ge (terminal_le_of_mem h.aleph h.size h.system hU.ultra ht hd)
  have he : ∃ x ∈ Q ∩ Iio i, ∀ γ ∈ P, (x,0) ∉ G γ := by
    by_contra! hn
    apply hU.ultra.1.not_eventually_of_forall_not _ (U.eventually_and hU.sites hm)
    intro l hl
    obtain ⟨γ,hγ,ha⟩ := hn l hl.1
    exact hl.2 γ hγ ha
  obtain ⟨x,⟨hx,hi⟩,ha⟩ := he
  obtain ⟨Y,z,p⟩ := h.carrier hx ha
  refine ⟨P,x,Y,z,Finset.subset_union_left,hv,?_,hi,p⟩
  intro n
  obtain ⟨γ,hγ,hs⟩ := hL n
  exact ⟨γ,Finset.mem_union_right _ hγ,hs⟩

end InfinitaryCombinatorics.PCF

/-!
# One anchor forces the whole carrier into every later relay law
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν κ : Cardinal.{u}} {k b : Point δ → Cardinal.{u}}
  {i j : Point δ} {E Q T S C : Set (Point δ)} {U : Ideal (Point δ)}
  {V : Point δ → Ideal (Point δ)} {G : Cardinal.{u} → Set (Point δ × ℕ)}
  {n m : ℕ} {D : Set (Iio i)} {I : Type u} {K : Ideal I} {e : I → Point δ} {v : I → ℕ}
  {F : Cardinal.{u} → Cardinal.{u}}
  {A H : Set (Point δ)} {g : Point δ → Point δ} {w : Point κ → Point δ}
  {d : ℕ} {X Y : Set (Point δ)} {l : Point δ} {r : I → Point δ × ℕ}
  {P R : Finset Cardinal.{u}} {x : Point δ} {z : Point δ → ℕ}
theorem RawRowCarrier.later (p : RawRowCarrier k G Q P x Y z) (h : CutRowData k μ G C)
    (hq : Q ⊆ E) (a : PrefixRelay k μ G E Q j U ν) (hx : x < j) :
    CutLaw Y j U := by
  have hm : U.Eventually fun l => ∀ γ ∈ P, (l,0) ∉ G γ := by
    refine finite_site_tests (P₁ := fun γ l => (l,0) ∉ G γ) ?_
    intro γ hγ
    have hy := (p.sites x).mp p.anchor
    apply (a.cut.ultra.eventually_or_eventually_not _).resolve_left
    intro hv
    have hs := a.test γ (terminal_tcf_support h.aleph h.size a.cut.ultra a.value hv)
    exact hy.2 γ hγ (hs (a.cover x (hq hy.1) hx))
  exact ⟨a.cut.ultra,U.eventually_mono (U.eventually_and a.cut.sites hm)
    (fun l hl => ⟨(p.sites l).mpr ⟨hl.1.1,hl.2⟩,hl.1.2⟩),a.cut.finalSeg⟩

/-- No later site need lie on a frozen local club to carry Y. -/
theorem RawRowCarrier.join (p : RawRowCarrier k G Q P x Y z) (h : CutRowData k μ G C)
    (hq : Q ⊆ E) (a : RelayTable k μ G E Q V b)
    (hU : CutLaw (relaySites k μ G E Q) j U) (hx : x < j) :
    CutLaw Y j (U.fubini V) := by
  have hf := a.join hU
  refine ⟨hf.ultra,?_,hf.finalSeg⟩
  apply U.eventually_mono (U.eventually_and hU.sites (hU.finalSeg x hx))
  rintro l ⟨⟨hl,hle⟩,hxl⟩
  have hw := p.later h hq (a.active _ hl) hxl
  exact (V l).eventually_mono hw.sites
    fun t ht => ⟨ht.1,(show t < l from ht.2).trans (show l < j from hle)⟩

end InfinitaryCombinatorics.PCF

/-!
# Values read over an admitted raw array relative to its actual terminal marginal
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν κ : Cardinal.{u}} {k b : Point δ → Cardinal.{u}}
  {i j : Point δ} {E Q T S C : Set (Point δ)} {U : Ideal (Point δ)}
  {V : Point δ → Ideal (Point δ)} {G : Cardinal.{u} → Set (Point δ × ℕ)}
  {n m : ℕ} {D : Set (Iio i)} {I : Type u} {K : Ideal I} {e : I → Point δ} {v : I → ℕ}
  {F : Cardinal.{u} → Cardinal.{u}}
  {A H : Set (Point δ)} {g : Point δ → Point δ} {w : Point κ → Point δ}
  {d : ℕ} {X Y : Set (Point δ)} {l : Point δ} {r : I → Point δ × ℕ}
  {P R : Finset Cardinal.{u}} {x : Point δ} {z : Point δ → ℕ}
/-- A variable height, arbitrary multiplicities and a proper ideal.
Every admitted second coordinate is large enough for its own first
coordinate, or selects the terminal row. -/
structure CarrierLaw (Y : Set (Point δ)) (z : Point δ → ℕ) (j : Point δ)
    (K : Ideal I) (r : I → Point δ × ℕ) : Prop extends StripeLaw Y 0 j K r where
  admitted : K.Eventually fun l => (r l).2 = 0 ∨ z (r l).1 < (r l).2

theorem RawRowCarrier.marginal (p : RawRowCarrier k G Q P x Y z)
    (h : CutRowData k μ G C) (hI : ∀ t, #I < rowArray k t)
    (w : CarrierLaw Y z j K r)
    (ht : HasTrueCofinality (frame (fun l => horizontalRow k 0 (r l).1) K) (length τ))
    (hv : HasTrueCofinality (frame (rowArray k ∘ r) K) (length ν)) :
    ν ≤ τ ∧ ν ∉ P := by
  have hr := (h.system.readout_iff (rowArray_regular h.aleph)
    (rowArray_progressive h.aleph h.size) hI w.proper r).mp hv
  have hu := (h.system.readout_iff (rowArray_regular h.aleph)
    (rowArray_progressive h.aleph h.size) hI w.proper
      (fun l => ((r l).1,0))).mp ht
  have hs := K.eventually_and w.sites w.admitted
  constructor
  · apply le_of_not_gt
    intro hn
    apply w.proper.not_eventually_of_forall_not _
      (K.eventually_and hs (K.eventually_and hu.1 (hr.2 τ hn)))
    intro l hl
    exact hl.2.2 (h.system.transitive τ ((r l).1,0) hl.2.1 (p.rows _ hl.1.1.1 _ hl.1.2).1)
  intro hn
  apply w.proper.not_eventually_of_forall_not _ (K.eventually_and hs hr.1)
  intro l hl
  exact (p.rows _ hl.1.1.1 _ hl.1.2).2 ν hn hl.2

end InfinitaryCombinatorics.PCF

/-!
# A single exclusion screen bounds all selected products above the local terminal
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν κ : Cardinal.{u}} {k b : Point δ → Cardinal.{u}}
  {i j : Point δ} {E Q T S C : Set (Point δ)} {U : Ideal (Point δ)}
  {V : Point δ → Ideal (Point δ)} {G : Cardinal.{u} → Set (Point δ × ℕ)}
  {n m : ℕ} {D : Set (Iio i)} {I : Type u} {K : Ideal I} {e : I → Point δ} {v : I → ℕ}
  {F : Cardinal.{u} → Cardinal.{u}}
  {A H : Set (Point δ)} {g : Point δ → Point δ} {w : Point κ → Point δ}
  {d : ℕ} {X Y : Set (Point δ)} {l : Point δ} {r : I → Point δ × ℕ}
  {P R : Finset Cardinal.{u}} {x : Point δ} {z : Point δ → ℕ}
/-- At the cut itself one does not need uncountable cofinality. -/
theorem RawRowCarrier.above (p : RawRowCarrier k G Q P x Y z)
    (h : CutRowData k μ G C) (hI : ∀ t, #I < rowArray k t)
    (w : CarrierLaw Y z j K r) (hx : j ∈ StrictLimitPoints Y)
    (hp : ∀ n, ∃ γ ∈ P, G (horizontalRow k n j) ⊆ G γ)
    (hv : HasTrueCofinality (frame (rowArray k ∘ r) K) (length ν)) :
    horizontalRow k 0 j < ν := by
  by_contra! hn
  have hr := true_length_regular (fun l => rowArray_regular h.aleph (r l)) w.proper hv
  obtain ⟨n,he⟩ := h.middle_row hr (w.lower h hI hx hv) hn
  have hu := ((h.system.readout_iff (rowArray_regular h.aleph)
    (rowArray_progressive h.aleph h.size) hI w.proper r).mp hv).1
  rw [he] at hu
  obtain ⟨γ,hγ,hsub⟩ := hp n
  apply w.proper.not_eventually_of_forall_not _
    (K.eventually_and (K.eventually_and w.sites w.admitted) hu)
  intro l hl
  exact (p.rows _ hl.1.1.1 _ hl.1.2).2 γ hγ (hsub hl.2)

theorem FrozenTrace.transfer_screen (f : FrozenTrace k G C i D) (h : CutRowData k μ G C)
    (hp : ∀ n, ∃ γ ∈ P, G (horizontalRow k n i) ⊆ G γ)
    (hj : StripeStation C i D j) :
    ∀ n, ∃ γ ∈ P, G (horizontalRow k n j) ⊆ G γ := by
  intro n
  obtain ⟨γ,hγ,hsub⟩ := hp n
  exact ⟨γ,hγ,(f.propagate h hj n).trans hsub⟩

end InfinitaryCombinatorics.PCF

/-!
# Unchanged laws and all mixed height selectors on the common carrier
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν κ : Cardinal.{u}} {k b : Point δ → Cardinal.{u}}
  {i j : Point δ} {E Q T S C : Set (Point δ)} {U : Ideal (Point δ)}
  {V : Point δ → Ideal (Point δ)} {G : Cardinal.{u} → Set (Point δ × ℕ)}
  {n m : ℕ} {D : Set (Iio i)} {I : Type u} {K : Ideal I} {e : I → Point δ} {v : I → ℕ}
  {F : Cardinal.{u} → Cardinal.{u}}
  {A H : Set (Point δ)} {g : Point δ → Point δ} {w : Point κ → Point δ}
  {d : ℕ} {X Y : Set (Point δ)} {l : Point δ} {r : I → Point δ × ℕ}
  {P R : Finset Cardinal.{u}} {x : Point δ} {z : Point δ → ℕ}
structure FullCarrierLaw (k : Point δ → Cardinal.{u}) (Y : Set (Point δ))
    (z : Point δ → ℕ) (P : Finset Cardinal.{u}) (j : Point δ)
    (τ : Cardinal.{u}) (U : Ideal (Point δ)) : Prop where
  cut : CutLaw Y j U
  terminal : HasTrueCofinality (frame (horizontalRow k 0) U) (length τ)
  select : ∀ v : Point δ → ℕ, (∀ l ∈ Y, v l = 0 ∨ z l < v l) →
    ∃ ν, ν.IsRegular ∧ horizontalRow k 0 j < ν ∧ ν ≤ τ ∧ ν ∉ P ∧
      HasTrueCofinality (frame (fun l => horizontalRow k (v l) l) U) (length ν)

theorem RawRowCarrier.full (p : RawRowCarrier k G Q P x Y z)
    (h : CutRowData k μ G C)
    (hp : ∀ n, ∃ γ ∈ P, G (horizontalRow k n j) ⊆ G γ)
    (hU : CutLaw Y j U)
    (ht : HasTrueCofinality (frame (horizontalRow k 0) U) (length τ)) :
    FullCarrierLaw k Y z P j τ U := by
  refine ⟨hU,ht,fun v hg => ?_⟩
  have hs : CarrierLaw Y z j U (fun l => (l,v l)) :=
    ⟨hU.stripe (fun l _ => Nat.eq_zero_or_pos (v l)),
      U.eventually_mono hU.sites fun l hl => hg l hl.1⟩
  obtain ⟨ν,hν,hv⟩ := ultra_tcf_indexed
    (a := fun l => horizontalRow k (v l) l) (fun l => rowArray_regular h.aleph (l,v l)) hU.ultra
  have hI := PeakReadings.point_size h.aleph h.size
  have hz := p.marginal h hI hs ht hv
  exact ⟨ν,hν,p.above h hI hs hU.strict_limit hp hv,hz.1,hz.2,hv⟩

end InfinitaryCombinatorics.PCF

/-!
# The original law and every tower composition keep their exact terminal value
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν κ : Cardinal.{u}} {k b : Point δ → Cardinal.{u}}
  {i j : Point δ} {E Q T S C : Set (Point δ)} {U : Ideal (Point δ)}
  {V : Point δ → Ideal (Point δ)} {G : Cardinal.{u} → Set (Point δ × ℕ)}
  {n m : ℕ} {D : Set (Iio i)} {I : Type u} {K : Ideal I} {e : I → Point δ} {v : I → ℕ}
  {F : Cardinal.{u} → Cardinal.{u}}
  {A H : Set (Point δ)} {g : Point δ → Point δ} {w : Point κ → Point δ}
  {d : ℕ} {X Y : Set (Point δ)} {l : Point δ} {r : I → Point δ × ℕ}
  {P R : Finset Cardinal.{u}} {x : Point δ} {z : Point δ → ℕ}
def FullCarrierAt (k b : Point δ → Cardinal.{u}) (T Y : Set (Point δ))
    (z : Point δ → ℕ) (P : Finset Cardinal.{u}) (j : Point δ)
    (V : Point δ → Ideal (Point δ)) : Prop :=
  FullCarrierLaw k Y z P j (b j) (V j) ∧
    ∀ U, CutLaw T j U → FullCarrierLaw k Y z P j (b j) (U.fubini V)

theorem RawRowCarrier.active (p : RawRowCarrier k G Q P x Y z)
    (q : RecurrentPrefixTower k μ G E Q T V b) (h : CutRowData k μ G C)
    (hq : Q ⊆ E) (hj : j ∈ T) (hx : x < j)
    (hp : ∀ n, ∃ γ ∈ P, G (horizontalRow k n j) ⊆ G γ) :
    FullCarrierAt k b T Y z P j V := by
  have a := q.table.active _ (q.active hj)
  refine ⟨p.full h hp (p.later h hq a hx) a.value,fun U hU => ?_⟩
  have hb := q.tail h.aleph h.size h.system hq Subset.rfl hU
  have ht := fubini_tcf (a := horizontalRow k 0) (fun l => rowArray_regular h.aleph (l,0))
    (fun l => (h.size l).trans (base_lt_horizontalRow k 0 l))
    V q.table.ultra q.table.value hU.ultra hb
  exact p.full h hp (p.join h hq q.table (hU.enlarge q.active) hx) ht

end InfinitaryCombinatorics.PCF

/-!
# One pointwise gate for the genuine marginal and all composable terminal laws
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν κ : Cardinal.{u}} {k b : Point δ → Cardinal.{u}}
  {i j : Point δ} {E Q T S C : Set (Point δ)} {U : Ideal (Point δ)}
  {V : Point δ → Ideal (Point δ)} {G : Cardinal.{u} → Set (Point δ × ℕ)}
  {n m : ℕ} {D : Set (Iio i)} {I : Type u} {K : Ideal I} {e : I → Point δ} {v : I → ℕ}
  {F : Cardinal.{u} → Cardinal.{u}}
  {A H : Set (Point δ)} {g : Point δ → Point δ} {w : Point κ → Point δ}
  {d : ℕ} {X Y : Set (Point δ)} {l : Point δ} {r : I → Point δ × ℕ}
  {P R : Finset Cardinal.{u}} {x : Point δ} {z : Point δ → ℕ}
/-- No thinning or replacement of V. The stronger quantifiers over laws
cost a height that can depend on the input site. A uniform height was
obtained on a merely cofinal stripe, not on a set in all of these laws. -/
theorem RecurrentPrefixTower.common_raw_laws
    (q : RecurrentPrefixTower k μ G E Q T V b) (h : CutRowData k μ G C)
    (hq : Q ⊆ E) (hi : i ∈ T) (hh : horizontalRow k 0 i < b i)
    (hr : ∀ γ ∈ R, γ < b i) :
    ∃ (P : Finset Cardinal.{u}) (x : Point δ) (Y : Set (Point δ)) (z : Point δ → ℕ),
      R ⊆ P ∧ (∀ γ ∈ P, γ < b i) ∧ x < i ∧ RawRowCarrier k G Q P x Y z ∧
      FullCarrierAt k b T Y z P i V ∧
      (∀ j ∈ relaySites k μ G E Q, x < j → CutLaw Y j (V j)) ∧
      ∀ (D : Set (Iio i)), FrozenTrace k G C i D →
        ∀ j ∈ T ∩ cutSlice C i D, x < j → FullCarrierAt k b T Y z P j V := by
  have a := q.table.active i (q.active hi)
  obtain ⟨P,x,Y,z,hsub,hlo,hp,hx,p⟩ := h.common_test a.cut a.value hh hr
  refine ⟨P,x,Y,z,hsub,hlo,hx,p,p.active q h hq hi hx hp,
    fun j hj hl => p.later h hq (q.table.active _ hj) hl,?_⟩
  intro D f j hj hl
  exact p.active q h hq hj.1 hl (f.transfer_screen h hp (Or.inr hj.2))

end InfinitaryCombinatorics.PCF

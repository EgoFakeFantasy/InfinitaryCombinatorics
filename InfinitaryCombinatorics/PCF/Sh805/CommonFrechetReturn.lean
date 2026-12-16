import InfinitaryCombinatorics.PCF.Sh805.AllHighReturn

/-!
# Actual inner lengths of every positive row and of the terminal row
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
  {d' : ℕ → Cardinal.{u}} {L' : ℕ → Point δ → Cardinal.{u}}
  {J : Ideal (Point δ)}

theorem SimultaneousFirstBlock.screen_size
    (p : SimultaneousFirstBlock k μ S i t a R e c b)
    (h : CutRowData k μ G C) (n : ℕ) : (b n).IsRegular ∧ δ < b n := by
  obtain ⟨V,hV,hv⟩ := p.screen.read (n := n) (m := n+1) fun _ => rfl
  have hl := isSuccLimit_of_mem_strictLimitPoints_univ
    (strictLimitPoints_mono (subset_univ S) hV.strict_limit)
  have hr (j) : (horizontalRow k (n+1) j).IsRegular := rowArray_regular h.aleph (j,n+1)
  exact ⟨true_length_regular hr hV.ultra.1 hv,
    (h.large i).trans (hV.lower h.continuous h.strict hl
      (h.continuous.singular h.strict hl h.uncountable (h.large i)) hr
      (base_lt_horizontalRow k (n+1)) hv)⟩

/-- All choices away from the owner range are immaterial.
The late and early inner readings on that range use the same inner law. -/
theorem OrderedCutSpine.all_lengths (w : OrderedCutSpine k μ S i a R e x q B)
    (h : CutRowData k μ G C) :
    ∃ L : ℕ → Point δ → Cardinal.{u},
      (∀ n j, (L n j).IsRegular ∧ δ < L n j) ∧
      ∀ j ∈ range e, ∀ n, HasTrueCofinality
        (frame (horizontalRow k n) (innerCutLaw x j)) (length (L n j)) := by
  classical
  letI : Nonempty (Point δ) := ⟨i⟩
  choose! t d hp using w.layers
  let W (j : Point δ) : ℕ → Cardinal.{u} :=
    fun n => Nat.casesOn (motive := fun _ => Cardinal.{u}) n (B j 0) (d j)
  let L n j := if j ∈ range e then W j n else horizontalRow k n j
  refine ⟨L,?_,?_⟩
  · intro n j
    by_cases hj : j ∈ range e
    · rw [show L n j = W j n from if_pos hj]
      cases n with
      | zero => exact (hp j hj).label_size h 0
      | succ n => exact (hp j hj).screen_size h n
    rw [show L n j = horizontalRow k n j from if_neg hj]
    exact ⟨rowArray_regular h.aleph (j,n),(h.large j).trans (base_lt_horizontalRow _ _ _)⟩
  intro j hj n
  rw [show L n j = W j n from if_pos hj]
  cases n with
  | zero => exact (hp j hj).actual 0
  | succ n => exact (hp j hj).screen.actual n

end InfinitaryCombinatorics.PCF

/-!
# Two different products over the same thinned owner ladder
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
  {d' : ℕ → Cardinal.{u}} {L' : ℕ → Point δ → Cardinal.{u}}
  {J : Ideal (Point δ)}

theorem ReturnedCutSpine.thin (w : ReturnedCutSpine k μ S T i t a R e x q B b)
    (h : CutRowData k μ G C) :
    ∃ f c d, FullReturnProducts k e f x c d := by
  classical
  obtain ⟨L,hL,hx⟩ := w.all_lengths h
  let A : ℕ ⊕ ℕ → Point δ → Cardinal.{u} := Sum.elim L (horizontalRow k)
  have hp (n : ℕ ⊕ ℕ) (j : Point δ) : (A n j).IsRegular ∧ #(Point δ) < A n j := by
    rw [Point,mk_ord_toType]
    cases n with
    | inl n => exact hL n j
    | inr n =>
      exact ⟨rowArray_regular h.aleph (j,n),(h.large j).trans (base_lt_horizontalRow _ _ _)⟩
  obtain ⟨f,u,hf,hz,hl,ht⟩ := thin_return_ladder w.returned.increasing
    (A := A) (fun n j => (hp n j).1) (fun n j => (hp n j).2)
  have hk := Ideal.finiteSet_isProper.pushforward f
  have hw := w.split hk hl
  refine ⟨f,u ∘ Sum.inl,u ∘ Sum.inr,hf,hz,hl,hw.proper_flat,?_,fun n => ht (.inr n)⟩
  intro n
  have hr (j) := (hL n j).1
  have hs (j) : (horizontalRow k n j).IsRegular := rowArray_regular h.aleph (j,n)
  obtain ⟨Φ,hΦ⟩ := hw.order hr hs (fun j hj => hx j hj n)
  exact (hΦ.tcf hk hw.proper_flat hr hs).mp (ht (.inl n))

end InfinitaryCombinatorics.PCF

/-!
# Common fixed readings under every proper extension, with no disintegration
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
  {d' : ℕ → Cardinal.{u}} {L' : ℕ → Point δ → Cardinal.{u}}
  {J : Ideal (Point δ)}

/-- Even a law not presented as a Fubini sum has the same
flattened values. Its pushforward has the separately recorded
direct values; this uses the actual owner map. -/
theorem FullReturnProducts.extension (z : FullReturnProducts k e f x c d')
    (ha : ∀ j, ℵ₀ ≤ k j) (hq : SplitLaw ((Ideal.finiteSet ℕ).pushforward f)
      (innerCutLaw x) (range e) q)
    (hu : U.IsProper)
    (hl : (((Ideal.finiteSet ℕ).pushforward f).fubini (innerCutLaw x)).Le U) (n : ℕ) :
    HasTrueCofinality (frame (horizontalRow k n) U) (length (c n)) ∧
    HasTrueCofinality (frame (horizontalRow k n) (U.pushforward q)) (length (d' n)) := by
  have hp : ((Ideal.finiteSet ℕ).pushforward f).Le (U.pushforward q) := by
    rw [← hq.project]
    exact Ideal.pushforward_mono hl q
  exact ⟨horizontalRow_extension ha z.proper hu hl (z.flat n),
    horizontalRow_extension ha (Ideal.finiteSet_isProper.pushforward f)
      (hu.pushforward q) hp (z.direct n)⟩

end InfinitaryCombinatorics.PCF

/-!
# Genuine high readings for the double Fréchet ideal itself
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
  {d' : ℕ → Cardinal.{u}} {L' : ℕ → Point δ → Cardinal.{u}}
  {J : Ideal (Point δ)}

/-- The positive threshold and all readings are chosen before any
extension. Sums of nonprincipal ultra laws are not needed. -/
structure LockedReadings (k : Point δ → Cardinal.{u}) (i t : Point δ)
    (a R' : ℕ) (e f : ℕ → Point δ) (x : Point δ → ℕ → Point δ)
    (c d : ℕ → Cardinal.{u}) : Prop extends FullReturnProducts k e f x c d where
  terminal : omegaStep (omegaStep (k i)) < c 0
  late : ∀ l, finStep (k t) (a+l+1) ≤ c (a+l+1) ∧ omegaStep (k i) < c (a+l+1)
  excluded : ∀ r ≥ R', ∀ m, c (m+1) ≠ finStep (k i) (r+1)
  singular : (((Ideal.finiteSet ℕ).pushforward f).fubini (innerCutLaw x)).Eventually
    fun l => (k l).IsSingular

theorem ReturnedCutSpine.lock (w : ReturnedCutSpine k μ S T i t a R e x q B b)
    (h : CutRowData k μ G C) :
    ∃ R' f c d, LockedReadings k i t a R' e f x c d := by
  obtain ⟨f,c,d,z⟩ := w.thin h
  let J := (Ideal.finiteSet ℕ).pushforward f
  have hj : J.IsProper := Ideal.finiteSet_isProper.pushforward _
  have hq := w.split hj z.refinement
  obtain ⟨K,hk,he⟩ := exists_ultrafilterDual_ideal_extending _ hj
  have hh : ((Ideal.finiteSet ℕ).pushforward e).Le K := fun X hx => he _ (z.refinement X hx)
  have hl : (J.fubini (innerCutLaw x)).Le (K.fubini (innerCutLaw x)) :=
    fun _ hx => he _ hx
  have ht (n) := (z.extension h.aleph hq (w.split hk.1 hh).proper_flat hl n).1
  obtain ⟨τ,hτ,_,_,hv⟩ := w.terminal hk hh
  have hlate (l) : finStep (k t) (a+l+1) ≤ c (a+l+1) ∧
      omegaStep (k i) < c (a+l+1) := by
    have hw := w.flat_high (n := l) hk hh (ht (a+l+1))
    exact ⟨(w.self.lower l).trans hw,
      ((lt_finStep_succ _ _).trans_le (w.self.late l).1).trans_le hw⟩
  obtain ⟨R',ho⟩ := early_flat_omission k i (J.fubini (innerCutLaw x)) a
  refine ⟨R',f,c,d,z,hτ.trans_eq (unique_tcf _ hv (ht 0)),hlate,?_,?_⟩
  · intro r hr m hm
    by_cases hma : m ≤ a
    · exact ho r hr m hma (hm ▸ z.flat (m+1))
    obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_ge hma)
    exact (finStep_lt_omegaStep (k i) (r+1)).not_ge
      ((hlate l).2.le.trans_eq hm)
  change J.Eventually fun j => (innerCutLaw x j).Eventually fun l => (k l).IsSingular
  apply J.eventually_mono hq.large
  intro j hj'
  obtain ⟨u,d,p⟩ := w.layers j hj'
  exact (Ideal.finiteSet ℕ).eventually_of_forall p.singular

end InfinitaryCombinatorics.PCF

/-!
# The original late inner schedule works for every proper owner law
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
  {d' : ℕ → Cardinal.{u}} {L' : ℕ → Point δ → Cardinal.{u}}
  {J : Ideal (Point δ)}

/-- Use the original length function, including its already chosen
values off the support. No dependence on the selected outer law. -/
theorem ReturnedCutSpine.locked_length (w : ReturnedCutSpine k μ S T i t a R e x q B b)
    (z : LockedReadings k i t a R' e f x c d')
    (h : CutRowData k μ G C) (n : ℕ)
    (hk : K.IsProper) (he : ((Ideal.finiteSet ℕ).pushforward f).Le K) :
    SplitRowLength k i a n e x q B K (fun j => B j (n+1)) (c (a+n+1)) := by
  have hp : ((Ideal.finiteSet ℕ).pushforward e).Le K :=
    fun Y hy => he _ (z.refinement Y hy)
  have hw := w.split hk hp
  have hr (j) := (w.input.labels j (n+1)).1
  have hs (l) := finStep_regular (h.aleph l) (a+n)
  have ht (j) (hj : j ∈ range e) : HasTrueCofinality
      (frame (fun l => finStep (k l) (a+n+1)) (innerCutLaw x j))
      (length (B j (n+1))) := by
    obtain ⟨u,d,p⟩ := w.layers j hj
    exact p.actual (n+1)
  obtain ⟨Φ,hΦ⟩ := hw.order hr hs ht
  have hl : (((Ideal.finiteSet ℕ).pushforward f).fubini (innerCutLaw x)).Le
      (K.fubini (innerCutLaw x)) := fun _ ha => he _ ha
  have hu := horizontalRow_extension h.aleph z.proper hw.proper_flat hl (z.flat (a+n+1))
  exact ⟨hw,fun _ _ => rfl,hr,ht,(hΦ.tcf hk hw.proper_flat hr hs).mpr hu,hu,
    ((finStep_strictMono_base _) (h.strict w.self.later)).le.trans (z.late n).1,
    true_length_regular hs hw.proper_flat hu⟩

end InfinitaryCombinatorics.PCF

/-!
# All positive-row exclusions persist on arbitrary extensions of the double ideal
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
  {d' : ℕ → Cardinal.{u}} {L' : ℕ → Point δ → Cardinal.{u}}
  {J : Ideal (Point δ)}

theorem LockedReadings.forbid (z : LockedReadings k i t a R' e f x c d')
    (ha : ∀ l, ℵ₀ ≤ k l) (hr : R' ≤ r)
    (hu : U.IsProper)
    (hl : (((Ideal.finiteSet ℕ).pushforward f).fubini (innerCutLaw x)).Le U)
    (m : ℕ) :
    ¬HasTrueCofinality (frame (fun l => finStep (k l) (m+1)) U)
      (length (finStep (k i) (r+1))) :=
  fun ht => z.excluded r hr m (unique_tcf _
    (horizontalRow_extension ha z.proper hu hl (z.flat (m+1))) ht)

end InfinitaryCombinatorics.PCF

/-!
# Actual low cofinalities for arbitrary extensions of the flattened Fréchet law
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
  {d' : ℕ → Cardinal.{u}} {L' : ℕ → Point δ → Cardinal.{u}}
  {J : Ideal (Point δ)}

/-- The scale may be given directly over J. We neither decompose J
nor ask it to be an ultrafilter. The same lower threshold works
on the early positive rows as well, whenever the cut exists. -/
theorem LockedReadings.low (z : LockedReadings k i t a R' e f x c d')
    (ha : ∀ l, ℵ₀ ≤ k l) (hr : R' ≤ r)
    (hl : (((Ideal.finiteSet ℕ).pushforward f).fubini (innerCutLaw x)).Le J)
    {F : Point τ → Section (fun l => finStep (k l) (m+1))}
    (p : RowScale J F) (hz : Order.cof (Iio α) = finStep (k i) (r+1))
    (hc : ScaleCut J F α g') :
    J.Eventually fun l => (g' l).cof < k l := by
  by_contra hn
  obtain ⟨U,hu,hle,hg⟩ :=
    (SetIdeal.positive_iff_ultra J {l | ¬ (g' l).cof < k l}).mp hn
  have he : (((Ideal.finiteSet ℕ).pushforward f).fubini (innerCutLaw x)).Le U :=
    fun Y hy => hle _ (hl Y hy)
  have hv := finStep_regular (ha i) r
  obtain ⟨u,_,_⟩ := fundamental hz.symm
  obtain ⟨x₀⟩ := point_nonempty hv
  letI : Nonempty (Iio α) := ⟨u x₀⟩
  have hc' : ScaleCut U F α g' := OrdinalProduct.ExactUpper.mono hc hle
  have p' : RowScale U F := by
    refine ⟨fun _ _ hx => hle _ (p.inc hx),fun y => ?_⟩
    obtain ⟨l,h⟩ := p.cofinal y
    exact ⟨l,hle _ h⟩
  obtain ⟨l,_,ht⟩ := hc'.slot p' hu ha (he _ z.singular) hv hz
    (U.eventually_mono hg fun _ hj => le_of_not_gt hj)
  exact z.forbid ha hr hu.1 he l ht

end InfinitaryCombinatorics.PCF

/-!
# Simultaneous stationary landings over proper owner laws, including Fréchet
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
  {d' : ℕ → Cardinal.{u}} {L' : ℕ → Point δ → Cardinal.{u}}
  {J : Ideal (Point δ)}

theorem ReturnedCutSpine.locked_landing (w : ReturnedCutSpine k μ S T i t a R e x q B b)
    (z₀ : LockedReadings k i t a R' e f x c d')
    (h : CutRowData k μ G C) (hi : Order.IsSuccLimit i)
    (hr : R' ≤ r) (hk : K.IsProper) (he : ((Ideal.finiteSet ℕ).pushforward f).Le K)
    (p : SplitRowLength k i a n e x q B K D τ)
    (hs : ∀ j ∈ range e, RowScale (innerCutLaw x j) (s j))
    (hY : RowScale K Y) (hF : RowScale (K.fubini (innerCutLaw x)) F) :
    PcfProject.Stationary {α : Point τ | ∃ (g : Point δ → Ordinal.{u}) (z : Section D),
      SplitCutReadings K (innerCutLaw x) s Y F α z g (k i) (finStep (k i) (r+1)) ∧
      SplitBoundary K (innerCutLaw x) s z g ∧
      ScaleCut (K.fubini (innerCutLaw x)) (flattenScale q s Y) α g ∧
      (K.fubini (innerCutLaw x)).Eventually fun l => (g l).cof < k l} := by
  have hl : (((Ideal.finiteSet ℕ).pushforward f).fubini (innerCutLaw x)).Le
      (K.fubini (innerCutLaw x)) := fun _ h => he _ h
  have hu := (w.locked_length z₀ h n hk he).flat
  have hv := (finStep_lt_omegaStep (k i) (r+1)).trans
    ((z₀.late n).2.trans_eq (unique_tcf _ hu p.flat))
  refine PcfProject.stationary_mono ?_ (w.profiled_landing h hi
    (fun Y hy => he _ (z₀.refinement Y hy)) p hs hY hF
    (finStep_regular (h.aleph i) r) (lt_finStep_succ _ _) hv)
  rintro α ⟨_,g,z,hc,hb,hf⟩
  exact ⟨g,z,hc,hb,hf,z₀.low h.aleph hr hl hF hc.cut
    (hc.ambient _ p.law.proper_flat (fun _ h => h)).1⟩

end InfinitaryCombinatorics.PCF

/-!
# The return threshold precedes the stationary choice of cut and of every law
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
  {d' : ℕ → Cardinal.{u}} {L' : ℕ → Point δ → Cardinal.{u}}
  {J : Ideal (Point δ)}

theorem FiniteRowClub.stationary_locked (hf : FiniteRowClub k μ)
    (hm : μ.IsSingular) (hd : δ.IsRegular) (hu : ℵ₀ < δ)
    (hk : ∀ i, δ < k i) (hb : ∀ i, k i < μ)
    (hg : StrictMono k) (hc : ContinuousBelow k)
    (he : ∀ ξ < μ, ∃ i, ξ < k i)
    (hw : ∀ i, pseudopower (omegaStep (k i)) = Order.succ (omegaStep (k i)))
    (hbad : ¬ OmegaOneClub k μ) (hS : PcfProject.Stationary S) :
    ∃ C G a R T x B R', IsClub C ∧ CutRowData k μ G C ∧
      T ⊆ StrictLimitPoints (S ∩ C) ∧ PcfProject.Stationary T ∧
      PcfProject.Stationary {i ∈ T | Order.IsSuccLimit i ∧
        Order.cof (Iio i) = ℵ₀ ∧ (k i).IsSingular ∧ (k i).ord.cof = ℵ₀ ∧
        ∃ t e q b f c d, horizontalRow k 0 t < μ ∧
          ReturnedCutSpine k μ (S ∩ C) T i t a R e x q B b ∧
          LockedReadings k i t a R' e f x c d} := by
  classical
  letI := Cardinal.noMaxOrder hd.aleph0_le
  letI := point_nonempty hd
  obtain ⟨C,G,a,R,T,x,B,hC,h,hT,hT',hs⟩ :=
    hf.stationary_all_high_return hm hd hu hk hb hg hc he hw hbad hS
  have hco : Order.cof (Point δ) = δ := (Ordinal.cof_toType _).trans hd.cof_ord
  have hω : Cardinal.lift.{u,0} (#ℕ) < Cardinal.lift.{0,u} (Order.cof (Point δ)) := by
    simpa only [mk_nat,lift_aleph0,hco] using
      (Cardinal.lift_lt.mpr hu : Cardinal.lift.{0,u} ℵ₀ < Cardinal.lift.{0,u} δ)
  let P (i : Point δ) (R' : ℕ) := ∃ t e q b f c d, horizontalRow k 0 t < μ ∧
    ReturnedCutSpine k μ (S ∩ C) T i t a R e x q B b ∧
    LockedReadings k i t a R' e f x c d
  let A := {i ∈ T | Order.IsSuccLimit i ∧ Order.cof (Iio i) = ℵ₀ ∧
    (k i).IsSingular ∧ (k i).ord.cof = ℵ₀ ∧ ∃ R', P i R'}
  have hA : PcfProject.Stationary A := by
    refine PcfProject.stationary_mono ?_ hs
    rintro i ⟨hj,hl,hi,hm',hc',t,e,q,b,ht,w⟩
    obtain ⟨R',f,c,d,z⟩ := w.lock h
    exact ⟨hj,hl,hi,hm',hc',R',t,e,q,b,f,c,d,ht,w,z⟩
  choose! g hy using fun i (hi : i ∈ A) => hi.2.2.2.2.2
  obtain ⟨R',Y,hY,hst,heq⟩ := exists_stationary_eqOn_const_of_small_codomain
    (hco.trans_ne hu.ne') hω g hA
  refine ⟨C,G,a,R,T,x,B,R',hC,h,hT,hT',PcfProject.stationary_mono ?_ hst⟩
  intro i hi
  obtain ⟨hj,hl,hi',hm',hc',_⟩ := hY hi
  have hx : P i R' := (show g i = R' from heq hi) ▸ hy _ (hY hi)
  exact ⟨hj,hl,hi',hm',hc',hx⟩

end InfinitaryCombinatorics.PCF
